import Recheck.Records

/-!
# Native `lyren export 1` reader

Parses Lyren's minimal "terms and claims only" export format (`lyren export 1`, emitted by
`lyr check --dependent --export <PATH|->` since Lyren `471f6e494e`, Refs #7581) and lowers
its dense 1-based DAG directly into a `Recheck.Dump` so that `recheck`, `--claims`, `--f1`,
and `--f2` all verify native `lyren export 1` files without `recheck/export.patch` or
`recheck/assemble.py`.
-/

namespace Recheck

private structure V1State where
  base : Nat := 65620
  recs : Array Rec := #[]
  index : Std.HashMap Nat Rec := {}
  names : Std.HashMap Nat String := {}
  /-- 1-based export node ID → synthetic arena address (slot 0 unused). -/
  nodeAddr : Array Nat := #[0]
  /-- `eff` node ID → `(effectCode, payloadAddr)`. -/
  effInfo : Std.HashMap Nat (Nat × Nat) := {}
  /-- Cached `nat` type record (tag 34) for `num_nat` marks. -/
  natTypeAddr : Option Nat := none
  /-- Cached `level` type record (tag 4) for `ldef` and `schema` domains. -/
  levelTypeAddr : Option Nat := none
  /-- Cached `num_nat 1` record for `add` lowered to polynomial tag 68. -/
  oneNatAddr : Option Nat := none
  /-- Number of top-level declarations emitted (`def`, `ldef`, `overload`, `sumgroup`, `opaque`, `axiom`). -/
  declCount : Nat := 0

private abbrev V1M := EStateM String V1State

private def allocRec (tag : Nat) (obligation : Nat := 0) (marks : Nat := 0)
    (x : Nat := 0) (y : Nat := 0) (z : Nat := 0) : V1M Nat := do
  let st ← get
  let addr := st.base + 20 * st.recs.size
  let r : Rec := { addr, tag, obligation, marks, pos := 0, x, y, z }
  set { st with recs := st.recs.push r, index := st.index.insert addr r }
  pure addr

private def patchRec (addr : Nat) (f : Rec → Rec) : V1M Unit := do
  let st ← get
  let some r := st.index[addr]? | throw s!"internal: missing record at {addr}"
  if addr < st.base || (addr - st.base) % 20 != 0 then
    throw s!"internal: misaligned record address {addr}"
  let idx := (addr - st.base) / 20
  if idx ≥ st.recs.size then throw s!"internal: record index out of bounds at {addr}"
  let r' := f r
  set { st with recs := st.recs.set! idx r', index := st.index.insert addr r' }

private def allocName (name : String) : V1M Nat := do
  if name == "_" || name.isEmpty then pure 0
  else
    let addr ← allocRec 14
    modify fun st => { st with names := st.names.insert addr name }
    pure addr

private def getNatTypeAddr : V1M Nat := do
  match (← get).natTypeAddr with
  | some a => pure a
  | none =>
    let a ← allocRec 34
    modify fun st => { st with natTypeAddr := some a }
    pure a

private def getLevelTypeAddr : V1M Nat := do
  match (← get).levelTypeAddr with
  | some a => pure a
  | none =>
    let a ← allocRec 4
    modify fun st => { st with levelTypeAddr := some a }
    pure a

private def getOneNatAddr : V1M Nat := do
  match (← get).oneNatAddr with
  | some a => pure a
  | none =>
    let nt ← getNatTypeAddr
    let a ← allocRec 2 (x := 1) (y := nt)
    modify fun st => { st with oneNatAddr := some a }
    pure a

/-- Encode an arbitrary natural number in Lyren's base-`10^9` limb format (`Dump.natAt`).
    Limb cells use tag `25` (ignored by `looseField`). -/
private partial def encodeNat (n : Nat) : V1M Nat := do
  if n < 1000000000 then pure n
  else
    let low := n % 1000000000
    let high ← encodeNat (n / 1000000000)
    let cell ← allocRec 25 (x := low) (y := high)
    pure (1000000000 + cell)

private def parseNatTok (tok : String) : V1M Nat := do
  if tok.isEmpty || !tok.all Char.isDigit then
    throw s!"expected natural number, got '{tok}'"
  match tok.toNat? with
  | some n => pure n
  | none => throw s!"invalid natural number '{tok}'"

/-- Resolve a required DAG reference `id` (must satisfy `1 ≤ id < curId`). -/
private def reqRef (curId : Nat) (tok : String) : V1M Nat := do
  let id ← parseNatTok tok
  if id == 0 || id ≥ curId then
    throw s!"node {curId}: invalid reference {id}"
  let st ← get
  let addr := st.nodeAddr[id]!
  if addr == 0 then throw s!"node {curId}: reference {id} has no term address"
  pure addr

/-- Resolve an optional DAG reference (`0` means absent, otherwise `1 ≤ id < curId`). -/
private def optRef (curId : Nat) (tok : String) : V1M Nat := do
  let id ← parseNatTok tok
  if id == 0 then pure 0
  else if id ≥ curId then throw s!"node {curId}: invalid optional reference {id}"
  else
    let st ← get
    let addr := st.nodeAddr[id]!
    if addr == 0 then throw s!"node {curId}: optional reference {id} has no term address"
    pure addr

private def recordNode (addr : Nat) : V1M Unit :=
  modify fun st => { st with nodeAddr := st.nodeAddr.push addr }

private def bumpDecl : V1M Unit :=
  modify fun st => { st with declCount := st.declCount + 1 }

private def expectArity (curId : Nat) (op : String) (toks : List String) (n : Nat) : V1M Unit := do
  if toks.length != n then
    throw s!"node {curId} ({op}): expected {n} arguments, got {toks.length}"

private def parseLine (line : String) : V1M Unit := do
  let curId := (← get).nodeAddr.size
  let parts := line.splitOn " "
  match parts with
  | [] | [""] => throw s!"node {curId}: empty line before end"
  | op :: args =>
    match op with
    -- Primitives & constants
    | "level" =>
      expectArity curId op args 0
      recordNode (← allocRec 4)
    | "u32" =>
      expectArity curId op args 0
      recordNode (← allocRec 5)
    | "bool" =>
      expectArity curId op args 0
      recordNode (← allocRec 6)
    | "true" =>
      expectArity curId op args 0
      recordNode (← allocRec 7)
    | "false" =>
      expectArity curId op args 0
      recordNode (← allocRec 8)
    | "nat" =>
      expectArity curId op args 0
      recordNode (← allocRec 34)
    | "usage" =>
      expectArity curId op args 0
      recordNode (← allocRec 35)
    | "num_u32" =>
      expectArity curId op args 1
      let n ← parseNatTok args[0]!
      let enc ← encodeNat n
      recordNode (← allocRec 2 (x := enc) (y := 0))
    | "num_nat" =>
      expectArity curId op args 1
      let n ← parseNatTok args[0]!
      let enc ← encodeNat n
      let nt ← getNatTypeAddr
      recordNode (← allocRec 2 (x := enc) (y := nt))

    -- Levels & universes
    | "lconst" =>
      expectArity curId op args 1
      let n ← parseNatTok args[0]!
      let enc ← encodeNat n
      recordNode (← allocRec 15 (x := 0) (y := enc))
    | "lvar" =>
      expectArity curId op args 2
      let k ← reqRef curId args[0]!
      let sh ← parseNatTok args[1]!
      let enc ← encodeNat sh
      recordNode (← allocRec 15 (x := k) (y := enc))
    | "lmax" =>
      expectArity curId op args 2
      let a ← reqRef curId args[0]!
      let b ← reqRef curId args[1]!
      recordNode (← allocRec 16 (x := a) (y := b))
    | "univ" =>
      expectArity curId op args 1
      let l ← reqRef curId args[0]!
      recordNode (← allocRec 3 (x := l))

    -- Binders, variables, terms, pairs
    | "key" =>
      if args.length != 1 && args.length != 2 then
        throw s!"node {curId} (key): expected 1 or 2 arguments, got {args.length}"
      let flags ← parseNatTok args[0]!
      if flags ≥ 256 then throw s!"node {curId} (key): flags byte {flags} > 255"
      let usage ← if args.length == 2 then reqRef curId args[1]! else pure 0
      recordNode (← allocRec 1 (marks := flags) (x := 0) (y := usage) (z := 0))
    | "var" =>
      expectArity curId op args 1
      let keyAddr ← reqRef curId args[0]!
      -- Map variable node directly to its binder key record address.
      recordNode keyAddr
    | "app" =>
      expectArity curId op args 2
      let fn ← reqRef curId args[0]!
      let arg ← reqRef curId args[1]!
      recordNode (← allocRec 10 (x := fn) (y := arg))
    | "pi" =>
      expectArity curId op args 3
      let k ← reqRef curId args[0]!
      let dom ← reqRef curId args[1]!
      let cod ← reqRef curId args[2]!
      recordNode (← allocRec 11 (x := k) (y := dom) (z := cod))
    | "lam" =>
      expectArity curId op args 3
      let k ← reqRef curId args[0]!
      let dom ← reqRef curId args[1]!
      let body ← reqRef curId args[2]!
      recordNode (← allocRec 12 (x := k) (y := dom) (z := body))
    | "schema" =>
      expectArity curId op args 2
      let k ← reqRef curId args[0]!
      let body ← reqRef curId args[1]!
      let lty ← getLevelTypeAddr
      recordNode (← allocRec 17 (x := k) (y := lty) (z := body))
    | "sigma" =>
      expectArity curId op args 3
      let k ← reqRef curId args[0]!
      let dom ← reqRef curId args[1]!
      let cod ← reqRef curId args[2]!
      recordNode (← allocRec 46 (x := k) (y := dom) (z := cod))
    | "pair" =>
      expectArity curId op args 3
      let a ← reqRef curId args[0]!
      let b ← reqRef curId args[1]!
      let ty ← reqRef curId args[2]!
      recordNode (← allocRec 47 (x := a) (y := b) (z := ty))
    | "proj" =>
      expectArity curId op args 2
      let p ← reqRef curId args[0]!
      let idx ← parseNatTok args[1]!
      recordNode (← allocRec 48 (x := p) (y := idx))

    -- Effect rows
    | "eff" =>
      expectArity curId op args 2
      let code ← parseNatTok args[0]!
      let payload ← optRef curId args[1]!
      modify fun st => { st with effInfo := st.effInfo.insert curId (code, payload) }
      recordNode 0
    | "effrow" =>
      if args.length < 2 then throw s!"node {curId} (effrow): too few arguments"
      let res ← reqRef curId args[0]!
      let n ← parseNatTok args[1]!
      let rest := args.drop 2
      if rest.length != n then
        throw s!"node {curId} (effrow): expected {n} effect IDs, got {rest.length}"
      let effIds ← rest.mapM parseNatTok
      let mut head := 0
      for eid in effIds.reverse do
        if eid == 0 || eid ≥ curId then throw s!"node {curId} (effrow): invalid eff ID {eid}"
        let some (code, payload) := (← get).effInfo[eid]?
          | throw s!"node {curId} (effrow): node {eid} is not an eff"
        let codeAddr ← allocRec 2 (x := code) (y := 0)
        head ← allocRec 95 (x := payload) (y := head) (z := codeAddr)
      recordNode (← allocRec 94 (x := res) (y := head))

    -- Sums, Booleans, Arithmetic
    | "elim_bool" =>
      expectArity curId op args 4
      let mot ← reqRef curId args[0]!
      let noB ← reqRef curId args[1]!
      let yesB ← reqRef curId args[2]!
      let tgt ← reqRef curId args[3]!
      let lk ← allocRec 53 (x := noB) (y := yesB) (z := 0)
      recordNode (← allocRec 79 (x := mot) (y := lk) (z := tgt))
    | "elim_nat" =>
      expectArity curId op args 4
      let mot ← reqRef curId args[0]!
      let zeroB ← reqRef curId args[1]!
      let stepB ← reqRef curId args[2]!
      let tgt ← reqRef curId args[3]!
      let lk ← allocRec 53 (x := zeroB) (y := stepB) (z := 0)
      recordNode (← allocRec 71 (x := mot) (y := lk) (z := tgt))
    | "elim_sum" =>
      if args.length < 2 then throw s!"node {curId} (elim_sum): too few arguments"
      let tgt ← reqRef curId args[0]!
      let nMot ← parseNatTok args[1]!
      let afterMotCount := args.drop 2
      if afterMotCount.length < 2 * nMot + 1 then
        throw s!"node {curId} (elim_sum): truncated motive list"
      let motToks := afterMotCount.take (2 * nMot)
      let afterMot := afterMotCount.drop (2 * nMot)
      let nMet ← parseNatTok afterMot[0]!
      let metToks := afterMot.drop 1
      if metToks.length != nMet then
        throw s!"node {curId} (elim_sum): expected {nMet} methods, got {metToks.length}"
      let mut motPairs : List (Nat × Nat) := []
      let mut cur := motToks
      while !cur.isEmpty do
        match cur with
        | sTok :: mTok :: rest =>
          let sAddr ← reqRef curId sTok
          let mAddr ← reqRef curId mTok
          motPairs := motPairs ++ [(sAddr, mAddr)]
          cur := rest
        | _ => throw s!"node {curId} (elim_sum): odd motive pair list"
      let mut motHead := 0
      for (sAddr, mAddr) in motPairs.reverse do
        motHead ← allocRec 53 (x := mAddr) (y := motHead) (z := sAddr)
      let metAddrs ← metToks.mapM (reqRef curId)
      let mut metHead := 0
      for mAddr in metAddrs.reverse do
        metHead ← allocRec 53 (x := mAddr) (y := metHead) (z := 0)
      recordNode (← allocRec 51 (x := motHead) (y := metHead) (z := tgt))
    | "add" =>
      expectArity curId op args 2
      let a ← reqRef curId args[0]!
      let b ← reqRef curId args[1]!
      -- Collapse `add (mul p c) b` with numeral `c` back into polynomial tag 68 `(p, c, b)`.
      let st ← get
      let (prod, coeff) ← match st.index[a]? with
        | some ra =>
          if ra.tag == 69 then
            match st.index[ra.y]? with
            | some rc => if rc.tag == 2 then pure (ra.x, ra.y) else pure (a, ← getOneNatAddr)
            | none => pure (a, ← getOneNatAddr)
          else pure (a, ← getOneNatAddr)
        | none => pure (a, ← getOneNatAddr)
      recordNode (← allocRec 68 (x := prod) (y := coeff) (z := b))
    | "mul" =>
      expectArity curId op args 2
      let a ← reqRef curId args[0]!
      let b ← reqRef curId args[1]!
      recordNode (← allocRec 69 (x := a) (y := b))
    | "le" =>
      expectArity curId op args 2
      let a ← reqRef curId args[0]!
      let b ← reqRef curId args[1]!
      recordNode (← allocRec 70 (x := a) (y := b))
    | "bound" =>
      expectArity curId op args 2
      let ord ← reqRef curId args[0]!
      let given ← optRef curId args[1]!
      recordNode (← allocRec 72 (x := ord) (y := given))
    | "joint" =>
      expectArity curId op args 2
      let a ← reqRef curId args[0]!
      let b ← reqRef curId args[1]!
      recordNode (← allocRec 73 (x := a) (y := b))
    | "scaled" =>
      expectArity curId op args 2
      let a ← reqRef curId args[0]!
      let b ← reqRef curId args[1]!
      recordNode (← allocRec 74 (x := a) (y := b))
    | "refuted" =>
      expectArity curId op args 2
      let mot ← reqRef curId args[0]!
      let prf ← reqRef curId args[1]!
      recordNode (← allocRec 75 (x := mot) (y := prf))

    -- Cubical paths, composition, Glue
    | "refl" =>
      expectArity curId op args 1
      let a ← reqRef curId args[0]!
      recordNode (← allocRec 36 (x := 0) (y := a) (z := 0))
    | "path" =>
      expectArity curId op args 3
      let c ← reqRef curId args[0]!
      let l ← reqRef curId args[1]!
      let r ← reqRef curId args[2]!
      recordNode (← allocRec 36 (x := c) (y := l) (z := r))
    | "elim_path" =>
      expectArity curId op args 3
      let mot ← reqRef curId args[0]!
      let base ← reqRef curId args[1]!
      let prf ← reqRef curId args[2]!
      recordNode (← allocRec 39 (x := mot) (y := base) (z := prf))
    | "atom" =>
      expectArity curId op args 3
      let dim ← reqRef curId args[0]!
      let dir ← parseNatTok args[1]!
      if dir > 1 then throw s!"node {curId} (atom): direction {dir} must be 0 or 1"
      let rest ← optRef curId args[2]!
      recordNode (← allocRec 54 (x := dim) (y := dir) (z := rest))
    | "face" =>
      expectArity curId op args 2
      let atom ← optRef curId args[0]!
      let rest ← optRef curId args[1]!
      recordNode (← allocRec 55 (x := atom) (y := rest))
    | "pline" =>
      expectArity curId op args 3
      let dim ← reqRef curId args[0]!
      let face ← optRef curId args[1]!
      let body ← reqRef curId args[2]!
      recordNode (← allocRec 64 (x := dim) (y := face) (z := body))
    | "papp" =>
      expectArity curId op args 4
      let p ← reqRef curId args[0]!
      let l ← reqRef curId args[1]!
      let r ← reqRef curId args[2]!
      let dim ← optRef curId args[3]!
      let ends ← allocRec 66 (x := l) (y := r)
      recordNode (← allocRec 65 (x := p) (y := ends) (z := dim))
    | "transp" =>
      expectArity curId op args 3
      let line ← reqRef curId args[0]!
      let face ← optRef curId args[1]!
      let val ← reqRef curId args[2]!
      recordNode (← allocRec 76 (x := line) (y := face) (z := val))
    | "side" =>
      expectArity curId op args 3
      let face ← optRef curId args[0]!
      let val ← reqRef curId args[1]!
      let rest ← optRef curId args[2]!
      recordNode (← allocRec 61 (x := face) (y := val) (z := rest))
    | "tube" =>
      expectArity curId op args 2
      let dim ← reqRef curId args[0]!
      let sides ← optRef curId args[1]!
      recordNode (← allocRec 78 (x := dim) (y := 0) (z := sides))
    | "comp" =>
      expectArity curId op args 3
      let ty ← reqRef curId args[0]!
      let tube ← reqRef curId args[1]!
      let base ← reqRef curId args[2]!
      recordNode (← allocRec 77 (x := ty) (y := tube) (z := base))
    | "glue" =>
      expectArity curId op args 2
      let baseTy ← reqRef curId args[0]!
      let sides ← optRef curId args[1]!
      recordNode (← allocRec 84 (x := baseTy) (y := 0) (z := sides))
    | "equiv_line" =>
      expectArity curId op args 2
      let t ← reqRef curId args[0]!
      let line ← optRef curId args[1]!
      recordNode (← allocRec 85 (x := t) (y := 0) (z := line))
    | "equiv" =>
      expectArity curId op args 6
      let t ← reqRef curId args[0]!
      let f ← reqRef curId args[1]!
      let g ← reqRef curId args[2]!
      let s ← reqRef curId args[3]!
      let c ← reqRef curId args[4]!
      let d ← reqRef curId args[5]!
      let l4 ← allocRec 53 (x := d) (y := 0)
      let l3 ← allocRec 53 (x := c) (y := l4)
      let l2 ← allocRec 53 (x := s) (y := l3)
      let l1 ← allocRec 53 (x := g) (y := l2)
      recordNode (← allocRec 85 (x := t) (y := f) (z := l1))
    | "glue_elem" =>
      expectArity curId op args 3
      let base ← reqRef curId args[0]!
      let ty ← reqRef curId args[1]!
      let sides ← optRef curId args[2]!
      recordNode (← allocRec 86 (x := base) (y := ty) (z := sides))
    | "unglue" =>
      expectArity curId op args 3
      let elem ← reqRef curId args[0]!
      let baseTy ← reqRef curId args[1]!
      let sides ← optRef curId args[2]!
      recordNode (← allocRec 87 (x := elem) (y := baseTy) (z := sides))

    -- Top-level declarations
    | "def" =>
      expectArity curId op args 3
      let ty ← reqRef curId args[0]!
      let val ← reqRef curId args[1]!
      let nameAddr ← allocName args[2]!
      let entry ← allocRec 19 (x := val) (y := ty)
      let decl ← allocRec 31 (obligation := 31) (x := nameAddr) (y := entry)
      bumpDecl
      recordNode decl
    | "ldef" =>
      expectArity curId op args 2
      let val ← reqRef curId args[0]!
      let nameAddr ← allocName args[1]!
      let lty ← getLevelTypeAddr
      let entry ← allocRec 19 (x := val) (y := lty)
      let decl ← allocRec 31 (obligation := 31) (x := nameAddr) (y := entry)
      bumpDecl
      recordNode decl
    | "overload" =>
      expectArity curId op args 6
      let split ← parseNatTok args[0]!
      let ty1 ← reqRef curId args[1]!
      let val1 ← reqRef curId args[2]!
      let ty2 ← reqRef curId args[3]!
      let val2 ← reqRef curId args[4]!
      let nameAddr ← allocName args[5]!
      let e1 ← allocRec 19 (x := val1) (y := ty1)
      let e2 ← allocRec 19 (x := val2) (y := ty2)
      let arms ← allocRec 28 (x := e1) (y := e2)
      let claim ← allocRec 29 (x := ty1) (y := ty2) (z := split)
      let entry ← allocRec 19 (x := arms) (y := claim)
      let decl ← allocRec 31 (obligation := 31) (x := nameAddr) (y := entry)
      bumpDecl
      recordNode decl
    | "sum" =>
      expectArity curId op args 3
      let params ← parseNatTok args[0]!
      if params ≥ 256 then throw s!"node {curId} (sum): params byte {params} > 255"
      let ty ← reqRef curId args[1]!
      let nameAddr ← allocName args[2]!
      let addr ← allocRec 49 (obligation := 49) (marks := params) (x := ty) (y := 0) (z := nameAddr)
      recordNode addr
    | "ctor" =>
      expectArity curId op args 3
      let sumAddr ← reqRef curId args[0]!
      let ty ← reqRef curId args[1]!
      let addr ← allocRec 50 (x := sumAddr) (y := ty) (z := 0)
      if args[2]! != "_" && !args[2]!.isEmpty then
        modify fun st => { st with names := st.names.insert addr args[2]! }
      recordNode addr
    | "sumgroup" =>
      if args.length < 2 then throw s!"node {curId} (sumgroup): too few arguments"
      let nSums ← parseNatTok args[0]!
      let afterNS := args.drop 1
      if afterNS.length < nSums + 1 then throw s!"node {curId} (sumgroup): truncated sum list"
      let sumToks := afterNS.take nSums
      let afterSums := afterNS.drop nSums
      let nCtors ← parseNatTok afterSums[0]!
      let ctorToks := afterSums.drop 1
      if ctorToks.length != nCtors then
        throw s!"node {curId} (sumgroup): expected {nCtors} ctors, got {ctorToks.length}"
      let sumAddrs ← sumToks.mapM (reqRef curId)
      let ctorAddrs ← ctorToks.mapM (reqRef curId)
      -- Link constructors into a singly-linked chain `c1 -> c2 -> ... -> 0`.
      let mut nextCtor := 0
      for cAddr in ctorAddrs.reverse do
        let nc := nextCtor
        patchRec cAddr fun r => { r with z := nc }
        nextCtor := cAddr
      let firstCtor := nextCtor
      -- Point every sum in the group to `firstCtor`.
      for sAddr in sumAddrs do
        patchRec sAddr fun r => { r with y := firstCtor }
      bumpDecl
      recordNode 0
    | "opaque" =>
      expectArity curId op args 3
      let ty ← reqRef curId args[0]!
      let val ← reqRef curId args[1]!
      let nameAddr ← allocName args[2]!
      let addr ← allocRec 67 (obligation := 67) (x := val) (y := ty) (z := nameAddr)
      bumpDecl
      recordNode addr
    | "axiom" =>
      expectArity curId op args 2
      let ty ← reqRef curId args[0]!
      let nameAddr ← allocName args[1]!
      let addr ← allocRec 67 (obligation := 67) (x := 0) (y := ty) (z := nameAddr)
      bumpDecl
      recordNode addr
    | _ =>
      throw s!"node {curId}: unknown opcode '{op}'"

private partial def parseBody : List String → V1M (Nat × Nat × List String)
  | [] => throw "lyren export 1: missing 'end' trailer"
  | line :: rest =>
    if line.startsWith "end " then
      match line.splitOn " " with
      | ["end", nTok, dTok] => do
        let n ← parseNatTok nTok
        let d ← parseNatTok dTok
        pure (n, d, rest)
      | _ => throw s!"malformed trailer: {line}"
    else do
      parseLine line
      parseBody rest

/-- Parse a `lyren export 1` file into a `Recheck.Dump` (`kernel := .accepted`, since
    `lyr check --dependent --export` only writes output when the kernel accepts). -/
def parseExportV1 (s : String) : Except String Dump := do
  let rawLines := s.splitOn "\n"
  let rest ← match rawLines with
    | "lyren export 1" :: rest => pure rest
    | _ => throw "not a lyren export 1 file"
  match (parseBody rest).run {} with
  | .error why _ => .error why
  | .ok (wantNodes, wantDecls, trailing) st =>
    match trailing with
    | [] | [""] => pure ()
    | extra :: _ => throw s!"unexpected line after trailer: {extra}"
    let gotNodes := st.nodeAddr.size - 1
    if gotNodes != wantNodes then
      throw s!"node count mismatch: header says {wantNodes}, got {gotNodes}"
    if st.declCount != wantDecls then
      throw s!"declaration count mismatch: header says {wantDecls}, got {st.declCount}"
    pure {
      textLength := 0
      recs := st.recs
      index := st.index
      stop := st.base + 20 * st.recs.size
      kernel := .accepted
      names := st.names
    }

/-- Auto-detect and parse either `lyren export 1` or legacy `lyren records 0`. -/
def parseAnyDump (s : String) : Except String Dump :=
  if s.startsWith "lyren export 1\n" || s == "lyren export 1" then
    parseExportV1 s
  else
    parseDump s

end Recheck
