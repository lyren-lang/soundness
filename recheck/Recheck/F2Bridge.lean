import Recheck.Check
import LyrenSoundness.F2.Core

/-!
# Bridge from `Recheck` (Lyren's exported arena) to `LyrenSoundness.F2` (Kubus)

Translates exported Lyren F2 units (`Recheck.Dump`) — including `Glue` (84), equivalences
(85), `glueEl` (86), `unglue` (87), `ua`, `hcompU`, higher inductive types (`49`/`50` with
path constructors such as `circle`, `Susp`, `Trunc`), `PathP`, `transp`, `hcomp`, `bool`,
`nat`, `data`, and `opaque` — into `LyrenSoundness.F2` (`KubusCore.Sig` extending
`f2Prelude`) and verifies them with `LyrenSoundness.F2.checkUnit` (`KubusCore.Kernel.checkSig`).

The translation is untrusted: `F2.checkUnit` verifies the translated signature from scratch
and produces a Lean proof `PLift (KubusCore.WfSig (f2Prelude ++ decls))`. Combined with
`Audit.F2.checker_consistent` (in `audit/Audit/F2Sound.lean`), any unit returning
`.verified decls h` has no closed term proving `1 ≤ 0` in Kubus's cubical sets model.
-/

namespace Recheck.F2Bridge

open LyrenSoundness LyrenSoundness.F2
open KubusCore (I Tm Ctor Arg DataDecl Entry Sig WfSig maxLevel)

inductive F2Verdict where
  /-- Verified by `LyrenSoundness.F2.checkUnit` (`KubusCore.Kernel.checkSig`). -/
  | verified (decls : List Entry) (wf : PLift (WfSig (f2Prelude ++ decls)))
  /-- Uses a construct outside the F2 bridge fragment. -/
  | unsupported (why : String)
  /-- Invalid records or rejected by Kubus's verified kernel. -/
  | rejected (why : String)
  /-- Step budget exhausted during translation. -/
  | limit

/-! ## Scope and global tracking -/

private inductive VarKind where
  | tm
  | dim
  deriving BEq, Repr

private def lookupTm (kinds : List VarKind) (scope : List Nat) (key : Nat) : Option Nat :=
  go kinds scope 0
where
  go : List VarKind → List Nat → Nat → Option Nat
    | .tm :: ks, a :: ss, acc => if a == key then some acc else go ks ss (acc + 1)
    | .dim :: ks, _ :: ss, acc => go ks ss acc
    | _, _, _ => none

private def lookupDim (kinds : List VarKind) (scope : List Nat) (key : Nat) : Option Nat :=
  go kinds scope 0
where
  go : List VarKind → List Nat → Nat → Option Nat
    | .dim :: ks, a :: ss, acc => if a == key then some acc else go ks ss (acc + 1)
    | .tm :: ks, _ :: ss, acc => go ks ss acc
    | _, _, _ => none

private inductive F2Global where
  | defConst (idx : Nat)
  | dataConst (idx : Nat) (decl : DataDecl)
  | ctorConst (dataIdx ctorIdx : Nat) (ddecl : DataDecl) (cdecl : Ctor)

private structure F2Env where
  globals : Std.HashMap Nat F2Global := {}

/-! ## Helpers for Kubus terms -/

private partial def transAtoms (d : Dump) (kinds : List VarKind) (scope : List Nat) (addr : Nat) :
    M I := nest do
  step
  if addr == 0 then return .one
  let r ← liftDM (d.record addr)
  if r.tag != 54 || r.y > 1 then fail s!"invalid dim atom at {addr}"
  let some di := lookupDim kinds scope r.x | fail s!"unbound dim atom at {addr}"
  let lit : I := if r.y == 1 then .var di else .neg (.var di)
  if r.z == 0 then pure lit
  else pure (.and lit (← transAtoms d kinds scope r.z))

private partial def transDim (d : Dump) (kinds : List VarKind) (scope : List Nat) (addr : Nat) :
    M I := nest do
  step
  if addr == 0 then return .zero
  let r ← liftDM (d.record addr)
  if r.tag != 55 then fail s!"invalid dim cell at {addr}"
  let c ← transAtoms d kinds scope r.x
  if r.y == 0 then pure c
  else pure (.or c (← transDim d kinds scope r.y))

private partial def transLvl (d : Dump) (addr : Nat) : M Nat := nest do
  step
  let r ← liftDM (d.record addr)
  match r.tag with
  | 15 =>
    if r.x != 0 then noRule "level polymorphism is outside F2"
    let n ← liftDM (d.natAt r.y)
    if n ≤ maxLevel then pure n
    else noRule s!"universe level {n} exceeds maxLevel ({maxLevel})"
  | 16 => pure (Nat.max (← transLvl d r.x) (← transLvl d r.y))
  | _ => fail s!"invalid level at {addr}"

private def symPath (p : Tm) : Tm :=
  .plam (.papp p.dshift (.neg (.var 0)))

/-- Convert a Lyren equivalence `(t, f, g, s, c, d)` (where `s : ∀ y, y = f (g y)`)
    into Kubus's `Tm.equiv T A = Σ (f : T → A), (y : A) → isContr (Σ (x : T), Path A (f x) y)`. -/
private def mkKubusEquiv (T A f g s c d : Tm) : Tm :=
  -- Under `y : A` (var 0):
  let T1 := T.shift
  let A1 := A.shift
  let f1 := f.shift
  let g1 := g.shift
  let s1 := s.shift
  let c1 := c.shift
  let d1 := d.shift
  let ctr : Tm := .pair (.app g1 (.var 0)) (symPath (.app s1 (.var 0)))
  -- Under `v : fiber T1 A1 f1 y` (var 0) and `y : A` (var 1):
  let fibTy := Tm.fiber T1 A1 f1 (.var 0)
  let x := Tm.fst (.var 0)
  let q' := Tm.snd (.var 0)
  let qSym := symPath q'
  let cApp := Tm.apps c1.shift [.var 1, x, qSym]
  let dApp := Tm.apps d1.shift [.var 1, x, qSym]
  -- Under `i : I` (I.var 0):
  let comp1 := Tm.papp cApp.dshift (.var 0)
  -- Under `j : I` (I.var 0), `i : I` (I.var 1):
  let comp2 := Tm.plam (.papp (.papp dApp.dshift.dshift (.var 1)) (.neg (.var 0)))
  let contr : Tm := .lam fibTy (.plam (.pair comp1 comp2))
  .pair f (.lam A (.pair ctr contr))

private def combineSplit : List (I × Tm) → I × Tm
  | [] => (.zero, .abort)
  | [(φ, u)] => (φ, u)
  | (φ, u) :: rest =>
    let (ψ, v) := combineSplit rest
    (.or φ ψ, .split φ u ψ v)

private def combineHcompSides : List (I × Tm) → I × Tm
  | [] => (.zero, .abort)
  | [(φ, u)] => (φ, u)
  | (φ, u) :: rest =>
    let (ψ, v) := combineHcompSides rest
    (.or φ ψ, .split φ.shift u ψ.shift v)

private def combineGlueSides : List (I × Tm × Tm) → I × Tm × Tm
  | [] => (.zero, .abort, .abort)
  | [(φ, T, e)] => (φ, T, e)
  | (φ, T, e) :: rest =>
    let (ψ, T', e') := combineGlueSides rest
    (.or φ ψ, .split φ T ψ T', .split φ e ψ e')

/-- Split an application spine in Lyren's arena into `(headAddr, argAddrs)`. -/
private partial def appSpine (d : Dump) (addr : Nat) : M (Nat × List Nat) := nest do
  step
  let r ← liftDM (d.record addr)
  if r.tag == 10 then
    let (h, args) ← appSpine d r.x
    pure (h, args ++ [r.y])
  else
    pure (addr, [])

/-- Split nested `papp` (65) around an application spine (for HIT path constructors `loop r`). -/
private partial def pappSpine (d : Dump) (addr : Nat) : M (Nat × List Nat × List Nat) := nest do
  step
  let r ← liftDM (d.record addr)
  if r.tag == 65 then
    let (h, args, dims) ← pappSpine d r.x
    pure (h, args, dims ++ [r.z])
  else
    let (h, args) ← appSpine d addr
    pure (h, args, [])

private def bindKey (d : Dump) (scope : List Nat) (key : Nat) : M (List Nat) := do
  let r ← liftDM (d.record key)
  if r.tag != 1 || r.x != 0 then fail s!"invalid binder key {key}"
  if scope.contains key then fail s!"duplicate binder key {key}"
  pure (key :: scope)

private def wrapLams : List Tm → Tm → Tm
  | [], body => body
  | A :: rest, body => .lam A (wrapLams rest body)

private def etaData (dIdx : Nat) (decl : DataDecl) (ps : List Tm) : M Tm := do
  let k := ps.length
  let n := decl.params.length
  if k == n then
    return .data dIdx (Tm.ofList ps)
  else if k > n then
    fail "data applied to too many parameters"
  else
    let rem := n - k
    let mut remTys : List Tm := []
    let mut prev : List Tm := ps.reverse
    for idx in List.range rem do
      let some raw := decl.params[k + idx]? | fail "internal param index"
      remTys := remTys ++ [raw.substList prev]
      prev := .var 0 :: prev.map (·.shift)
    let psShifted := ps.map (·.wkN rem 0)
    let vars := (List.range rem).map fun j => Tm.var (rem - 1 - j)
    pure (wrapLams remTys (.data dIdx (Tm.ofList (psShifted ++ vars))))

private def etaCtor (dIdx cIdx : Nat) (ddecl : DataDecl) (cdecl : Ctor)
    (args : List Tm) (rs : List I) : M Tm := do
  let np := ddecl.params.length
  let na := cdecl.args.length
  let nd := cdecl.dims
  let total := np + na
  if args.length > total || rs.length > nd then
    fail "constructor applied to too many arguments"
  if args.length == total && rs.length == nd then
    let ps := Tm.ofList (args.take np)
    let as := Tm.ofList (args.drop np)
    return .con dIdx cIdx ps as rs
  else
    let remA := total - args.length
    let remD := nd - rs.length
    -- Build remaining term binder types
    let fullTys := ddecl.params ++ cdecl.argTys dIdx np
    let mut remTys : List Tm := []
    let mut prev : List Tm := args.reverse
    for idx in List.range remA do
      let some raw := fullTys[args.length + idx]? | fail "internal ctor arg index"
      remTys := remTys ++ [raw.substList prev]
      prev := .var 0 :: prev.map (·.shift)
    let argsShifted := args.map (·.wkN remA remD)
    let vars := (List.range remA).map fun j => Tm.var (remA - 1 - j)
    let allArgs := argsShifted ++ vars
    let rsShifted := rs.map (·.ren (· + remD))
    let dvars := (List.range remD).map fun j => I.var (remD - 1 - j)
    let body := Tm.con dIdx cIdx (Tm.ofList (allArgs.take np))
      (Tm.ofList (allArgs.drop np)) (rsShifted ++ dvars)
    let withPlams := (List.range remD).foldl (fun acc _ => Tm.plam acc) body
    pure (wrapLams remTys withPlams)

/-! ## Term translation (`Dump` → `KubusCore.Tm`) -/

mutual

partial def transEquiv (d : Dump) (env : F2Env) (kinds : List VarKind) (scope : List Nat)
    (A : Tm) (addr : Nat) : M (Tm × Tm) := nest do
  step
  let r ← liftDM (d.record addr)
  if r.tag != 85 then fail s!"expected equiv (85) at {addr}"
  let T ← transTerm d env kinds scope r.x
  if r.y == 0 then
    if r.z == 0 then
      -- Identity equivalence on T
      let idF := Tm.lam T (.var 0)
      pure (T, .pair idF (Tm.idIsEquiv T idF))
    else
      -- Line equivalence along line (64) from A to T (reversed for Kubus `lineEquiv`)
      let lineRec ← liftDM (d.record r.z)
      if lineRec.tag != 64 then fail s!"expected line (64) in equiv at {addr}"
      let innerScope ← bindKey d scope lineRec.x
      let lineBody ← transTerm d env (.dim :: kinds) innerScope lineRec.z
      let revLine := lineBody.dsubst fun | 0 => .neg (.var 0) | n + 1 => .var (n + 1)
      pure (T, Tm.lineEquiv revLine)
  else
    let f ← transTerm d env kinds scope r.y
    let l1 ← liftDM (d.record r.z)
    if l1.tag != 53 then fail s!"invalid equiv links at {addr}"
    let g ← transTerm d env kinds scope l1.x
    let l2 ← liftDM (d.record l1.y)
    if l2.tag != 53 then fail s!"invalid equiv links at {addr}"
    let s ← transTerm d env kinds scope l2.x
    let l3 ← liftDM (d.record l2.y)
    if l3.tag != 53 then fail s!"invalid equiv links at {addr}"
    let c ← transTerm d env kinds scope l3.x
    let l4 ← liftDM (d.record l3.y)
    if l4.tag != 53 then fail s!"invalid equiv links at {addr}"
    let dProof ← transTerm d env kinds scope l4.x
    pure (T, mkKubusEquiv T A f g s c dProof)

partial def transGlueSides (d : Dump) (env : F2Env) (kinds : List VarKind) (scope : List Nat)
    (A : Tm) (addr : Nat) : M (List (I × Tm × Tm)) := nest do
  step
  if addr == 0 then return []
  let r ← liftDM (d.record addr)
  if r.tag != 61 then fail s!"expected side (61) at {addr}"
  let φ ← transDim d kinds scope r.x
  let (T, e) ← transEquiv d env kinds scope A r.y
  pure ((φ, T, e) :: (← transGlueSides d env kinds scope A r.z))

partial def transGluePoints (d : Dump) (env : F2Env) (kinds : List VarKind) (scope : List Nat)
    (addr : Nat) : M (List (I × Tm)) := nest do
  step
  if addr == 0 then return []
  let r ← liftDM (d.record addr)
  if r.tag != 61 then fail s!"expected point side (61) at {addr}"
  let φ ← transDim d kinds scope r.x
  let pt ← transTerm d env kinds scope r.y
  pure ((φ, pt) :: (← transGluePoints d env kinds scope r.z))

partial def transHcompSides (d : Dump) (env : F2Env) (kinds : List VarKind) (scope : List Nat)
    (key addr : Nat) : M (List (I × Tm)) := nest do
  step
  if addr == 0 then return []
  let r ← liftDM (d.record addr)
  if r.tag != 61 then fail s!"expected tube side (61) at {addr}"
  let φ ← transDim d kinds scope r.x
  let innerScope ← bindKey d scope key
  let u ← transTerm d env (.dim :: kinds) innerScope r.y
  pure ((φ, u) :: (← transHcompSides d env kinds scope key r.z))

partial def transTerm (d : Dump) (env : F2Env) (kinds : List VarKind) (scope : List Nat)
    (addr : Nat) : M Tm := nest do
  step
  -- Check for applied `data` / `ctor` (including path constructor `loop r`)
  let (headAddr, rawArgs, rawDims) ← pappSpine d addr
  if let some g := env.globals[headAddr]? then
    match g with
    | .dataConst dIdx decl =>
      if rawDims.isEmpty then
        let args' ← rawArgs.mapM (transTerm d env kinds scope)
        return ← etaData dIdx decl args'
    | .ctorConst dIdx cIdx ddecl cdecl =>
      if rawArgs.length ≤ ddecl.params.length + cdecl.args.length && rawDims.length ≤ cdecl.dims then
        let args' ← rawArgs.mapM (transTerm d env kinds scope)
        let dims' ← rawDims.mapM (transDim d kinds scope)
        return ← etaCtor dIdx cIdx ddecl cdecl args' dims'
    | _ => pure ()
  let r ← liftDM (d.record addr)
  match r.tag with
  | 1 =>
    match lookupTm kinds scope addr with
    | some j => pure (.var j)
    | none => fail s!"variable {addr} out of scope"
  | 2 =>
    let n ← liftDM (d.natAt r.x)
    if r.y < 3 then
      if n ≤ 64 then pure (F2.u32Lit n)
      else noRule "large u32 literal in F2 bridge"
    else if (← liftDM (d.record r.y)).tag == 34 then
      if n ≤ 64 then pure (F2.natLit n)
      else noRule "large nat literal in F2 bridge"
    else
      if n ≤ 64 then pure (F2.u32Lit n)
      else noRule "large u32 literal in F2 bridge"
  | 3 => pure (.univ (← transLvl d r.x))
  | 4 => noRule "level type is outside F2"
  | 5 => pure U32Ty
  | 6 => pure BoolTy
  | 7 => pure btrue
  | 8 => pure bfalse
  | 34 => pure NatTy
  | 35 => noRule "usage type is outside F2"
  | 10 =>
    let argR ← liftDM (d.record r.y)
    if argR.tag == 15 || argR.tag == 16 then noRule "level application is outside F2"
    pure (.app (← transTerm d env kinds scope r.x) (← transTerm d env kinds scope r.y))
  | 11 =>
    let codR ← liftDM (d.record r.z)
    if codR.tag == 94 then noRule "effect rows are outside F2"
    let dom ← transTerm d env kinds scope r.y
    let inner ← bindKey d scope r.x
    pure (.pi dom (← transTerm d env (.tm :: kinds) inner r.z))
  | 17 => noRule "level polymorphism is outside F2"
  | 12 =>
    let domR ← liftDM (d.record r.y)
    if domR.tag == 4 then noRule "level lambda is outside F2"
    let dom ← transTerm d env kinds scope r.y
    let inner ← bindKey d scope r.x
    pure (.lam dom (← transTerm d env (.tm :: kinds) inner r.z))
  | 46 =>
    let dom ← transTerm d env kinds scope r.y
    let inner ← bindKey d scope r.x
    pure (.sigma dom (← transTerm d env (.tm :: kinds) inner r.z))
  | 47 =>
    pure (.pair (← transTerm d env kinds scope r.x) (← transTerm d env kinds scope r.y))
  | 48 =>
    if r.y == 0 then pure (.fst (← transTerm d env kinds scope r.x))
    else if r.y == 1 then pure (.snd (← transTerm d env kinds scope r.x))
    else fail s!"projection index {r.y} out of range"
  | 36 =>
    if r.z == 0 then
      if r.x == 0 then
        let a ← transTerm d env kinds scope r.y
        pure (.plam a.dshift)
      else fail s!"malformed path at {addr}"
    else
      let a ← transTerm d env kinds scope r.y
      let b ← transTerm d env kinds scope r.z
      let cR ← liftDM (d.record r.x)
      if cR.tag == 64 then
        if cR.y != 0 then fail "line of types with a face"
        let inner ← bindKey d scope cR.x
        let line ← transTerm d env (.dim :: kinds) inner cR.z
        pure (.path line a b)
      else
        let c ← transTerm d env kinds scope r.x
        pure (.path c.dshift a b)
  | 64 =>
    let inner ← bindKey d scope r.x
    pure (.plam (← transTerm d env (.dim :: kinds) inner r.z))
  | 65 =>
    let p ← transTerm d env kinds scope r.x
    let dim ← transDim d kinds scope r.z
    pure (.papp p dim)
  | 76 =>
    let lineR ← liftDM (d.record r.x)
    if lineR.tag != 64 || lineR.y != 0 then fail s!"invalid transport line at {addr}"
    let face ← transDim d kinds scope r.y
    let inner ← bindKey d scope lineR.x
    let line ← transTerm d env (.dim :: kinds) inner lineR.z
    let x ← transTerm d env kinds scope r.z
    pure (.transp line face x)
  | 77 =>
    let A ← transTerm d env kinds scope r.x
    let tubeR ← liftDM (d.record r.y)
    if tubeR.tag != 78 then fail s!"invalid comp tube at {addr}"
    let sides ← transHcompSides d env kinds scope tubeR.x tubeR.z
    let (φ, u) := combineHcompSides sides
    let base ← transTerm d env kinds scope r.z
    pure (.hcomp A φ u base)
  | 84 =>
    -- Glued type `Glue A [φ ↦ (T, e)]`
    let A ← transTerm d env kinds scope r.x
    let sides ← transGlueSides d env kinds scope A r.z
    let (φ, T, e) := combineGlueSides sides
    pure (.glue A φ T e)
  | 86 =>
    -- Glued element `glue [φ ↦ t] base`
    let base ← transTerm d env kinds scope r.x
    let tyR ← liftDM (d.record r.y)
    if tyR.tag != 84 then fail s!"glue element type is not Glue at {addr}"
    let A ← transTerm d env kinds scope tyR.x
    let gSides ← transGlueSides d env kinds scope A tyR.z
    let (_, _, e) := combineGlueSides gSides
    let pts ← transGluePoints d env kinds scope r.z
    let (φ, t) := combineSplit pts
    pure (.glueEl φ e t base)
  | 87 =>
    -- `unglue`
    let g ← transTerm d env kinds scope r.x
    let A ← transTerm d env kinds scope r.y
    let gSides ← transGlueSides d env kinds scope A r.z
    let (φ, _, e) := combineGlueSides gSides
    pure (.unglue φ e g)
  | 39 =>
    -- Path induction (`pelim m b p`) translated via CCHM singleton contraction:
    -- `transp (i. m (p @ i) (j. p @ (i ∧ j))) φ b` (with `φ = 1` when `p` is syntactically `refl`)
    let m ← transTerm d env kinds scope r.x
    let b ← transTerm d env kinds scope r.y
    let p ← transTerm d env kinds scope r.z
    let pR ← liftDM (d.record r.z)
    let isSyntacticRefl := pR.tag == 36 && pR.z == 0 && pR.x == 0
    let phi : I := if isSyntacticRefl then .one else .zero
    let pAt := Tm.papp p.dshift (.var 0)
    let pSeg := Tm.plam (.papp p.dshift.dshift (.and (.var 1) (.var 0)))
    let line := match m.dshift with
      | .lam _ (.lam _ body) => body.subst (fun | 0 => pSeg | 1 => pAt | n + 2 => .var n) I.var
      | m' => Tm.apps m' [pAt, pSeg]
    pure (.transp line phi b)
  | 79 =>
    let lk ← liftDM (d.record r.y)
    if lk.tag != 53 || lk.z != 0 then fail s!"invalid bool cases at {addr}"
    let mot ← transTerm d env kinds scope r.x
    let noB ← transTerm d env kinds scope lk.x
    let yesB ← transTerm d env kinds scope lk.y
    let tgt ← transTerm d env kinds scope r.z
    let motBody := match mot with | .lam _ body => body | _ => Tm.app mot.shift (.var 0)
    pure (.elim boolIdx .tnil motBody (.tcons noB (.tcons yesB .tnil)) tgt)
  | 68 =>
    let prod ← transTerm d env kinds scope r.x
    let coeff ← transTerm d env kinds scope r.y
    let rest ← transTerm d env kinds scope r.z
    pure (.app (.app (.const addIdx) (.app (.app (.const mulIdx) prod) coeff)) rest)
  | 69 =>
    pure (.app (.app (.const mulIdx) (← transTerm d env kinds scope r.x))
      (← transTerm d env kinds scope r.y))
  | 70 =>
    pure (leApp (← transTerm d env kinds scope r.x) (← transTerm d env kinds scope r.y))
  | 71 | 72 | 73 | 74 | 75 => noRule "Lyren arithmetic/order proof is outside F2 bridge (use F1)"
  | 51 =>
    -- Inductive elimination (single non-indexed sum)
    let motL ← liftDM (d.record r.x)
    if motL.tag != 53 || motL.y != 0 then noRule "mutual inductive elimination is outside F2"
    let sumAddr := motL.z
    let some (.dataConst dIdx ddecl) := env.globals[sumAddr]?
      | noRule "induction over non-F2 sum"
    let motFn ← transTerm d env kinds scope motL.x
    -- Collect method terms
    let mut mAddr := r.y
    let mut mTerms : List Tm := []
    let mut fuel := d.recs.size + 1
    while mAddr >= 3 && fuel > 0 do
      fuel := fuel - 1
      let mr ← liftDM (d.record mAddr)
      if mr.tag != 53 then fail s!"invalid method link at {mAddr}"
      mTerms := mTerms ++ [← transTerm d env kinds scope mr.x]
      mAddr := mr.y
    if mTerms.length != ddecl.ctors.length then fail "method count mismatch"
    let tgt ← transTerm d env kinds scope r.z
    -- Infer parameters from the motive's domain (expected `data dIdx ps → U`)
    let motR ← liftDM (d.record motL.x)
    let ps ← if ddecl.params.isEmpty then pure ([] : List Tm)
      else if motR.tag == 12 then
        let (h, pAddrs) ← appSpine d motR.y
        if h != sumAddr || pAddrs.length != ddecl.params.length then
          noRule "cannot extract sum parameters from motive in F2 bridge"
        pAddrs.mapM (transTerm d env kinds scope)
      else noRule "non-lambda motive on parameterized sum in F2 bridge"
    let motBody := match motFn with | .lam _ body => body | _ => Tm.app motFn.shift (.var 0)
    -- Reorder methods when a constructor has dims > 0 or multiple rec args
    let mut branches : List Tm := []
    for (m, cdecl) in mTerms.zip ddecl.ctors do
      if cdecl.recPos.length ≤ 1 && cdecl.dims == 0 then
        branches := branches ++ [m]
      else if cdecl.args.length == 1 && cdecl.recPos.length == 1 && cdecl.dims == 1 then
        let S := Tm.data dIdx (Tm.ofList ps)
        let b := Tm.lam S (.lam (Tm.app motFn.shift (.var 0))
          (.plam (.papp (Tm.apps (m.wkN 2 1) [.var 1, .var 0]) (.var 0))))
        branches := branches ++ [b]
      else if cdecl.args.length == 2 && cdecl.recPos.length == 2 && cdecl.dims == 1 then
        let S := Tm.data dIdx (Tm.ofList ps)
        let b := Tm.lam S (.lam S.shift (.lam (Tm.app (motFn.wkN 2 0) (.var 1))
          (.lam (Tm.app (motFn.wkN 3 0) (.var 1))
            (.plam (.papp (Tm.apps (m.wkN 4 1) [.var 3, .var 1, .var 2, .var 0]) (.var 0))))))
        branches := branches ++ [b]
      else if cdecl.recPos.length == 0 && cdecl.dims == 1 then
        -- e.g. `loop : base = base` or `merid (a : A) : north = south`
        if cdecl.args.length == 0 then
          branches := branches ++ [.plam (.papp m.dshift (.var 0))]
        else noRule "complex HIT eliminator branch is outside F2 bridge"
      else noRule "complex inductive eliminator branch is outside F2 bridge"
    pure (.elim dIdx (Tm.ofList ps) motBody (Tm.ofList branches) tgt)
  | 49 | 50 | 67 =>
    match env.globals[addr]? with
    | some (.defConst idx) => pure (.const idx)
    | some (.dataConst dIdx decl) => etaData dIdx decl []
    | some (.ctorConst dIdx cIdx ddecl cdecl) => etaCtor dIdx cIdx ddecl cdecl [] []
    | none => fail s!"unbound constant {addr}"
  | tag => fail s!"unexpected record tag {tag} at {addr}"

end

/-! ## Translating sum / HIT declarations (`49` + `50`) -/

private partial def peelParams (d : Dump) (env : F2Env) (kinds : List VarKind) (scope : List Nat) :
    Nat → Nat → M (List Tm × List VarKind × List Nat × Nat)
  | 0, addr => pure ([], kinds, scope, addr)
  | n + 1, addr => do
    let r ← liftDM (d.record addr)
    if r.tag == 17 then noRule "level-parameterized sum is outside F2"
    if r.tag != 11 then fail "sum has fewer parameters than declared"
    let dom ← transTerm d env kinds scope r.y
    let inner ← bindKey d scope r.x
    let (rest, k', s', body) ← peelParams d env (.tm :: kinds) inner n r.z
    pure (dom :: rest, k', s', body)

/-- Parse a constructor's arguments and optional 1D path boundary (`a = b`). -/
private partial def parseCtorBody (d : Dump) (env : F2Env) (sumAddr dIdx np : Nat)
    (kinds : List VarKind) (scope : List Nat) (addr : Nat) :
    M (List Arg × Nat × List (I × Tm)) := nest do
  step
  let r ← liftDM (d.record addr)
  match r.tag with
  | 11 =>
    -- Check if domain is the sum itself at its own parameters (`recur`) or non-recursive (`point`)
    let (h, pAddrs) ← appSpine d r.y
    let arg ← if h == sumAddr && pAddrs.length == np then
        pure Arg.recur
      else
        pure (Arg.point (← transTerm d env kinds scope r.y))
    let inner ← bindKey d scope r.x
    let (restArgs, dims, bnd) ← parseCtorBody d env sumAddr dIdx np (.tm :: kinds) inner r.z
    pure (arg :: restArgs, dims, bnd)
  | 36 =>
    -- 1D path constructor `l = r`!
    if r.z == 0 then fail "malformed path constructor"
    let left ← transTerm d env kinds scope r.y
    let right ← transTerm d env kinds scope r.z
    pure ([], 1, [(.neg (.var 0), left), (.var 0, right)])
  | _ =>
    let (h, pAddrs) ← appSpine d addr
    if h == sumAddr && pAddrs.length == np then
      pure ([], 0, [])
    else
      noRule "indexed or non-standard constructor result is outside F2 bridge"

private def translateSum (d : Dump) (env : F2Env) (dIdx : Nat) (r : Rec) :
    M (DataDecl × List (Nat × Nat × Ctor)) := do
  let members := membersOf d r
  if members.length != 1 then noRule "mutual inductive group is outside F2 bridge"
  if r.y < 3 then fail "sum without constructors"
  let ctors ← constructorsFrom r.y
  let np := r.marks
  let (params, pKinds, pScope, remFam) ← peelParams d env [] [] np r.x
  let famEnd ← liftDM (d.record remFam)
  let level ← match famEnd.tag with
    | 3 => transLvl d famEnd.x
    | 11 => noRule "indexed inductive family is outside F2 bridge"
    | _ => fail "sum family does not end in a universe"
  -- Pre-register dataConst so recursive & path-boundary terms can reference `dIdx` and earlier ctors
  let mut curDecl : DataDecl := { level, params, ctors := [] }
  let mut curEnv : F2Env := { globals := env.globals.insert r.addr (.dataConst dIdx curDecl) }
  let mut ctorList : List Ctor := []
  let mut ctorMeta : List (Nat × Nat × Ctor) := []
  let mut cIdx := 0
  for c in ctors do
    let (_, cKinds, cScope, cBody) ← peelParams d curEnv [] [] np c.y
    let _ := pKinds; let _ := pScope
    let (args, dims, bnd) ← parseCtorBody d curEnv r.addr dIdx np cKinds cScope cBody
    let cdecl : Ctor := { args, dims, bnd }
    ctorList := ctorList ++ [cdecl]
    curDecl := { level, params, ctors := ctorList }
    curEnv := {
      globals := (curEnv.globals.insert r.addr (.dataConst dIdx curDecl)).insert
        c.addr (.ctorConst dIdx cIdx curDecl cdecl)
    }
    ctorMeta := ctorMeta ++ [(c.addr, cIdx, cdecl)]
    cIdx := cIdx + 1
  pure (curDecl, ctorMeta)

/-! ## Translating an entire dump into F2 declarations -/

def translateDumpM (d : Dump) : M (List Entry) := do
  for r in d.recs do
    if let some field := looseField d r then
      fail s!"a field of the record at {r.addr} names no record: {field}"
  for r in d.recs do
    let obliged := r.tag == 31 || r.tag == 32 || r.tag == 49 || r.tag == 67
    if obliged != (r.obligation != 0) || (obliged && r.obligation != r.tag) then
      fail s!"the record at {r.addr} has a wrong obligation"
  let mut env : F2Env := {}
  let mut decls : List Entry := []
  let baseLen := f2Prelude.length
  for r in d.recs do
    match r.tag with
    | 31 =>
      let entry ← liftDM (d.record r.y)
      if entry.tag != 19 then fail "a declaration without a value and a type"
      let claimR ← liftDM (d.record entry.y)
      if claimR.tag == 4 then noRule "level definition is outside F2"
      if claimR.tag == 29 then noRule "two-clause definition is outside F2"
      let valR ← liftDM (d.record entry.x)
      if claimR.tag == 5 && valR.tag == 2 && valR.y != 0 then
        fail "a numeral with a mark is no u32"
      let ty ← transTerm d env [] [] entry.y
      let body ← transTerm d env [] [] entry.x
      decls := decls ++ [.defn body ty]
    | 67 =>
      if r.x == 0 then fail "an assumption: an opaque definition without a body"
      let ty ← transTerm d env [] [] r.y
      let body ← transTerm d env [] [] r.x
      let idx := baseLen + decls.length
      decls := decls ++ [.defn body ty]
      env := { globals := env.globals.insert r.addr (.defConst idx) }
    | 49 =>
      let dIdx := baseLen + decls.length
      let (ddecl, ctorMeta) ← translateSum d env dIdx r
      decls := decls ++ [.data ddecl]
      let mut g := env.globals.insert r.addr (.dataConst dIdx ddecl)
      for (cAddr, cIdx, cdecl) in ctorMeta do
        g := g.insert cAddr (.ctorConst dIdx cIdx ddecl cdecl)
      env := { globals := g }
    | _ => pure ()
  pure decls

/-- Translate an exported Lyren dump `d` into `f2Prelude ++ decls` and verify it with
    `LyrenSoundness.F2.checkUnit` (`KubusCore.Kernel.checkSig`). -/
def verifyDump (d : Dump) (recheckFuel : Nat := 20000000) : F2Verdict :=
  match translateDumpM d { fuel := recheckFuel, dump := d } with
  | .error (.unsupported why) _ => .unsupported why
  | .error (.invalid why) _ => .rejected why
  | .error .limit _ => .limit
  | .ok decls _ =>
    match F2.checkUnit decls with
    | .ok wf => .verified decls wf
    | .error why =>
      if (why.splitOn "fuel").length > 1 then .limit
      else if (why.splitOn "parameter type larger than the inductive type").length > 1 then
        .unsupported "sum parameter universe exceeds sum universe (outside Kubus F2)"
      else .rejected why

end Recheck.F2Bridge
