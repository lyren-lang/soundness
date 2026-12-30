import Recheck.Check
import LyrenSoundness.F2.Core

/-!
# Bridge from `Recheck` (Lyren's exported arena) to `LyrenSoundness.F2` (Kubus)

Translates exported Lyren F2 units (`Recheck.Dump`) — including `Glue` (84), equivalences
(85), `glueEl` (86), `unglue` (87), `ua`, `hcompU`, higher inductive types (`49`/`50` with
path constructors such as `circle`, `Susp`, `Trunc`), `PathP`, `pelim` (via CCHM `transp`
along singleton contraction), `transp`, `hcomp`, `bool`, `nat`, `natrec`, `u32`, `data`,
`opaque`, and on-demand monomorphization of level-polymorphic `opaque` (`67`) and `sum`
(`49`) declarations — into `LyrenSoundness.F2` (`KubusCore.Sig` extending `f2Prelude`) and
verifies them with `LyrenSoundness.F2.checkUnit` (`KubusCore.Kernel.checkSig`).

The translation is untrusted: `F2.checkUnit` verifies the translated signature from scratch
and produces a Lean proof `PLift (KubusCore.WfSig (f2Prelude ++ decls))`. Combined with
`Audit.F2.checker_consistent`, `checker_canonicity_bool`, and `checker_canonicity_nat`
(in `audit/Audit/F2Sound.lean`), any unit returning `.verified decls h` has no closed term
proving `1 ≤ 0` and satisfies `Bool`/`Nat` canonicity in Kubus's cubical sets model.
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
  /-- Step budget exhausted during translation or checking. -/
  | limit

/-! ## Scope, level environment, and stateful monomorphization -/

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

private def lookupLvl (lvlEnv : List (Nat × Nat)) (key : Nat) : Option Nat :=
  match lvlEnv with
  | [] => none
  | (k, v) :: rest => if k == key then some v else lookupLvl rest key

private inductive F2Global where
  | defConst (idx : Nat)
  | dataConst (idx : Nat) (decl : DataDecl)
  | ctorConst (dataIdx ctorIdx : Nat) (ddecl : DataDecl) (cdecl : Ctor)

private structure PolyOpaque where
  nLvl : Nat
  tyAddr : Nat
  valAddr : Nat

private structure PolySum where
  r : Rec
  nLvl : Nat

private structure F2State where
  decls : List Entry := []
  globals : Std.HashMap Nat F2Global := {}
  polyOpaques : Std.HashMap Nat PolyOpaque := {}
  polySums : Std.HashMap Nat PolySum := {}
  polyCtorOwner : Std.HashMap Nat (Nat × Nat) := {}
  monoOpaques : Std.HashMap (Nat × List Nat) Nat := {}
  monoSums : Std.HashMap (Nat × List Nat) (Nat × DataDecl × List Ctor) := {}
  usedPelim : Bool := false

private abbrev F2M := StateT F2State M

private def liftM {α} (x : M α) : F2M α := StateT.lift x
private def liftD {α} (x : DM α) : F2M α := liftM (liftDM x)
private def failF2 {α} (msg : String) : F2M α := liftM (fail msg)
private def noRuleF2 {α} (msg : String) : F2M α := liftM (noRule msg)
private def stepF2 : F2M Unit := liftM step

private def nestF2 {α} (x : F2M α) : F2M α := fun st => nest (x st)

/-! ## Helpers for Kubus terms -/

private partial def transAtoms (d : Dump) (kinds : List VarKind) (scope : List Nat) (addr : Nat) :
    F2M I := nestF2 do
  stepF2
  if addr == 0 then return .one
  let r ← liftD (d.record addr)
  if r.tag != 54 || r.y > 1 then failF2 s!"invalid dim atom at {addr}"
  let some di := lookupDim kinds scope r.x | failF2 s!"unbound dim atom at {addr}"
  let lit : I := if r.y == 1 then .var di else .neg (.var di)
  if r.z == 0 then pure lit
  else pure (.and lit (← transAtoms d kinds scope r.z))

private partial def transDim (d : Dump) (kinds : List VarKind) (scope : List Nat) (addr : Nat) :
    F2M I := nestF2 do
  stepF2
  if addr == 0 then return .zero
  let r ← liftD (d.record addr)
  if r.tag != 55 then failF2 s!"invalid dim cell at {addr}"
  let c ← transAtoms d kinds scope r.x
  if r.y == 0 then pure c
  else pure (.or c (← transDim d kinds scope r.y))

private partial def transLvl (d : Dump) (lvlEnv : List (Nat × Nat)) (addr : Nat) :
    F2M Nat := nestF2 do
  stepF2
  let r ← liftD (d.record addr)
  match r.tag with
  | 15 =>
    let off ← liftD (d.natAt r.y)
    let n ← if r.x == 0 then pure off
      else match lookupLvl lvlEnv r.x with
        | some base => pure (base + off)
        | none => noRuleF2 "level polymorphism is outside F2"
    if n ≤ maxLevel then pure n
    else noRuleF2 s!"universe level {n} exceeds maxLevel ({maxLevel})"
  | 16 => pure (Nat.max (← transLvl d lvlEnv r.x) (← transLvl d lvlEnv r.y))
  | _ => failF2 s!"invalid level at {addr}"

private partial def countLeadingSchemas (d : Dump) (addr : Nat) : F2M Nat := nestF2 do
  stepF2
  let r ← liftD (d.record addr)
  if r.tag == 17 then
    pure (1 + (← countLeadingSchemas d r.z))
  else
    pure 0

private def symPath (p : Tm) : Tm :=
  .plam (.papp p.dshift (.neg (.var 0)))

/-- Convert a Lyren equivalence `(t, f, g, s, c, d)` (where `s : ∀ y, y = f (g y)`)
    into Kubus's `Tm.equiv T A = Σ (f : T → A), (y : A) → isContr (Σ (x : T), Path A (f x) y)`. -/
private def mkKubusEquiv (T A f g s c d : Tm) : Tm :=
  let T1 := T.shift
  let A1 := A.shift
  let f1 := f.shift
  let g1 := g.shift
  let s1 := s.shift
  let c1 := c.shift
  let d1 := d.shift
  let ctr : Tm := .pair (.app g1 (.var 0)) (symPath (.app s1 (.var 0)))
  let fibTy := Tm.fiber T1 A1 f1 (.var 0)
  let x := Tm.fst (.var 0)
  let q' := Tm.snd (.var 0)
  let qSym := symPath q'
  let cApp := Tm.apps c1.shift [.var 1, x, qSym]
  let dApp := Tm.apps d1.shift [.var 1, x, qSym]
  let comp1 := Tm.papp cApp.dshift (.var 0)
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
private partial def appSpine (d : Dump) (addr : Nat) : F2M (Nat × List Nat) := nestF2 do
  stepF2
  let r ← liftD (d.record addr)
  if r.tag == 10 then
    let (h, args) ← appSpine d r.x
    pure (h, args ++ [r.y])
  else
    pure (addr, [])

/-- Split nested `papp` (65) around an application spine (for HIT path constructors `loop r`). -/
private partial def pappSpine (d : Dump) (addr : Nat) : F2M (Nat × List Nat × List Nat) := nestF2 do
  stepF2
  let r ← liftD (d.record addr)
  if r.tag == 65 then
    let (h, args, dims) ← pappSpine d r.x
    pure (h, args, dims ++ [r.z])
  else
    let (h, args) ← appSpine d addr
    pure (h, args, [])

private def bindKey (d : Dump) (scope : List Nat) (key : Nat) : F2M (List Nat) := do
  let r ← liftD (d.record key)
  if r.tag != 1 || r.x != 0 then failF2 s!"invalid binder key {key}"
  if scope.contains key then failF2 s!"duplicate binder key {key}"
  pure (key :: scope)

private def wrapLams : List Tm → Tm → Tm
  | [], body => body
  | A :: rest, body => .lam A (wrapLams rest body)

private def etaData (dIdx : Nat) (decl : DataDecl) (ps : List Tm) : F2M Tm := do
  let k := ps.length
  let n := decl.params.length
  if k == n then
    return .data dIdx (Tm.ofList ps)
  else if k > n then
    failF2 "data applied to too many parameters"
  else
    let rem := n - k
    let mut remTys : List Tm := []
    let mut prev : List Tm := ps.reverse
    for idx in List.range rem do
      let some raw := decl.params[k + idx]? | failF2 "internal param index"
      remTys := remTys ++ [raw.substList prev]
      prev := .var 0 :: prev.map (·.shift)
    let psShifted := ps.map (·.wkN rem 0)
    let vars := (List.range rem).map fun j => Tm.var (rem - 1 - j)
    pure (wrapLams remTys (.data dIdx (Tm.ofList (psShifted ++ vars))))

private def etaCtor (dIdx cIdx : Nat) (ddecl : DataDecl) (cdecl : Ctor)
    (args : List Tm) (rs : List I) : F2M Tm := do
  let np := ddecl.params.length
  let na := cdecl.args.length
  let nd := cdecl.dims
  let total := np + na
  if args.length > total || rs.length > nd then
    failF2 "constructor applied to too many arguments"
  if args.length == total && rs.length == nd then
    let ps := Tm.ofList (args.take np)
    let as := Tm.ofList (args.drop np)
    return .con dIdx cIdx ps as rs
  else
    let remA := total - args.length
    let remD := nd - rs.length
    let fullTys := ddecl.params ++ cdecl.argTys dIdx np
    let mut remTys : List Tm := []
    let mut prev : List Tm := args.reverse
    for idx in List.range remA do
      let some raw := fullTys[args.length + idx]? | failF2 "internal ctor arg index"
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

/-- Peel `lvls.length` leading schema (`17`) binders, binding each level key to its concrete level. -/
private def peelSchemas (d : Dump) (lvlEnv : List (Nat × Nat)) :
    List Nat → Nat → F2M (List (Nat × Nat) × Nat)
  | [], addr => pure (lvlEnv, addr)
  | l :: rest, addr => do
    let r ← liftD (d.record addr)
    if r.tag != 17 then failF2 s!"expected level schema (17) at {addr}"
    peelSchemas d ((r.x, l) :: lvlEnv) rest r.z

/-- Peel `lvls.length` leading level lambdas (`12` with dom `4`), binding each key to its concrete level. -/
private def peelLevelLams (d : Dump) (lvlEnv : List (Nat × Nat)) :
    List Nat → Nat → F2M (List (Nat × Nat) × Nat)
  | [], addr => pure (lvlEnv, addr)
  | l :: rest, addr => do
    let r ← liftD (d.record addr)
    if r.tag != 12 then noRuleF2 "level-polymorphic opaque body is not a level lambda"
    let domR ← liftD (d.record r.y)
    if domR.tag != 4 then noRuleF2 "level-polymorphic opaque lambda domain is not level"
    peelLevelLams d ((r.x, l) :: lvlEnv) rest r.z

/-! ## Term translation & on-demand monomorphization (`Dump` → `KubusCore.Tm`) -/

mutual

partial def monoOpaque (d : Dump) (addr : Nat) (po : PolyOpaque) (lvls : List Nat) : F2M Nat := do
  if let some idx := (← get).monoOpaques[(addr, lvls)]? then
    return idx
  let (tyLvlEnv, tyBodyAddr) ← peelSchemas d [] lvls po.tyAddr
  let (valLvlEnv, valBodyAddr) ← peelLevelLams d [] lvls po.valAddr
  let ty ← transTerm d tyLvlEnv [] [] tyBodyAddr
  let body ← transTerm d valLvlEnv [] [] valBodyAddr
  let st ← get
  let idx := f2Prelude.length + st.decls.length
  set { st with
    decls := st.decls ++ [Entry.defn body ty]
    monoOpaques := st.monoOpaques.insert (addr, lvls) idx
  }
  pure idx

partial def monoSum (d : Dump) (ps : PolySum) (lvls : List Nat) :
    F2M (Nat × DataDecl × List Ctor) := do
  let r := ps.r
  if let some hit := (← get).monoSums[(r.addr, lvls)]? then
    return hit
  let members := membersOf d r
  if members.length != 1 then noRuleF2 "mutual inductive group is outside F2 bridge"
  if r.y < 3 then failF2 "sum without constructors"
  let ctors ← liftM (constructorsFrom r.y)
  if r.marks < ps.nLvl then failF2 "sum marks smaller than level parameters"
  let np := r.marks - ps.nLvl
  let (famLvlEnv, famAfterLvl) ← peelSchemas d [] lvls r.x
  let (params, _, _, remFam) ← peelParams d famLvlEnv [] [] np famAfterLvl
  let famEnd ← liftD (d.record remFam)
  let level ← match famEnd.tag with
    | 3 => transLvl d famLvlEnv famEnd.x
    | 11 => noRuleF2 "indexed inductive family is outside F2 bridge"
    | _ => failF2 "sum family does not end in a universe"
  -- Reserve `dIdx` AFTER translating parameter types (which may themselves monomorphize earlier sums/opaques)
  let dIdx := f2Prelude.length + (← get).decls.length
  let mut curDecl : DataDecl := { level, params, ctors := [] }
  modify fun st => { st with
    decls := st.decls ++ [.data curDecl]
    monoSums := st.monoSums.insert (r.addr, lvls) (dIdx, curDecl, [])
  }
  let mut ctorList : List Ctor := []
  for c in ctors do
    let (cLvlEnv, cAfterLvl) ← peelSchemas d [] lvls c.y
    let (_, cKinds, cScope, cBody) ← peelParams d cLvlEnv [] [] np cAfterLvl
    let (args, dims, bnd) ← parseCtorBody d cLvlEnv r.addr dIdx ps.nLvl np cKinds cScope cBody
    let cdecl : Ctor := { args, dims, bnd }
    ctorList := ctorList ++ [cdecl]
    curDecl := { level, params, ctors := ctorList }
    -- Update placeholder entry in `decls` and `monoSums` so later constructors see earlier ones
    let declSlot := dIdx - f2Prelude.length
    modify fun st => { st with
      decls := st.decls.set declSlot (.data curDecl)
      monoSums := st.monoSums.insert (r.addr, lvls) (dIdx, curDecl, ctorList)
    }
  pure (dIdx, curDecl, ctorList)

partial def peelParams (d : Dump) (lvlEnv : List (Nat × Nat)) (kinds : List VarKind)
    (scope : List Nat) : Nat → Nat → F2M (List Tm × List VarKind × List Nat × Nat)
  | 0, addr => pure ([], kinds, scope, addr)
  | n + 1, addr => do
    let r ← liftD (d.record addr)
    if r.tag == 17 then noRuleF2 "level-parameterized sum is outside F2"
    if r.tag != 11 then failF2 "sum has fewer parameters than declared"
    let dom ← transTerm d lvlEnv kinds scope r.y
    let inner ← bindKey d scope r.x
    let (rest, k', s', body) ← peelParams d lvlEnv (.tm :: kinds) inner n r.z
    pure (dom :: rest, k', s', body)

private partial def hasDataIdx (dIdx : Nat) : Tm → Bool
  | .data idx _ => idx == dIdx
  | .con idx _ _ _ _ => idx == dIdx
  | .elim idx _ _ _ _ => idx == dIdx
  | .pi a b | .lam a b | .app a b | .sigma a b | .pair a b =>
    hasDataIdx dIdx a || hasDataIdx dIdx b
  | .fst a | .snd a | .plam a | .papp a _ => hasDataIdx dIdx a
  | .path a b c | .hcomp a _ b c | .glue a _ b c | .glueEl _ a b c =>
    hasDataIdx dIdx a || hasDataIdx dIdx b || hasDataIdx dIdx c
  | .transp a _ b | .unglue _ a b => hasDataIdx dIdx a || hasDataIdx dIdx b
  | .split _ a _ b => hasDataIdx dIdx a || hasDataIdx dIdx b
  | .tcons a b => hasDataIdx dIdx a || hasDataIdx dIdx b
  | _ => false

partial def parseCtorBody (d : Dump) (lvlEnv : List (Nat × Nat)) (sumAddr dIdx nLvl np : Nat)
    (kinds : List VarKind) (scope : List Nat) (addr : Nat) :
    F2M (List Arg × Nat × List (I × Tm)) := nestF2 do
  stepF2
  let r ← liftD (d.record addr)
  match r.tag with
  | 11 =>
    let (h, pAddrs) ← appSpine d r.y
    let arg ← if h == sumAddr && pAddrs.length == nLvl + np then
        pure Arg.recur
      else
        let dom ← transTerm d lvlEnv kinds scope r.y
        if hasDataIdx dIdx dom then
          noRuleF2 "higher-order recursive constructor argument is outside F2 bridge"
        pure (Arg.point dom)
    let inner ← bindKey d scope r.x
    let (restArgs, dims, bnd) ← parseCtorBody d lvlEnv sumAddr dIdx nLvl np (.tm :: kinds) inner r.z
    pure (arg :: restArgs, dims, bnd)
  | 36 =>
    if r.z == 0 then failF2 "malformed path constructor"
    let left ← transTerm d lvlEnv kinds scope r.y
    let right ← transTerm d lvlEnv kinds scope r.z
    pure ([], 1, [(.neg (.var 0), left), (.var 0, right)])
  | _ =>
    let (h, pAddrs) ← appSpine d addr
    if h == sumAddr && pAddrs.length == nLvl + np then
      pure ([], 0, [])
    else
      noRuleF2 "indexed or non-standard constructor result is outside F2 bridge"

partial def transEquiv (d : Dump) (lvlEnv : List (Nat × Nat)) (kinds : List VarKind)
    (scope : List Nat) (A : Tm) (addr : Nat) : F2M (Tm × Tm) := nestF2 do
  stepF2
  let r ← liftD (d.record addr)
  if r.tag != 85 then failF2 s!"expected equiv (85) at {addr}"
  let T ← transTerm d lvlEnv kinds scope r.x
  if r.y == 0 then
    if r.z == 0 then
      let idF := Tm.lam T (.var 0)
      pure (T, .pair idF (Tm.idIsEquiv T idF))
    else
      let lineRec ← liftD (d.record r.z)
      if lineRec.tag != 64 then failF2 s!"expected line (64) in equiv at {addr}"
      let innerScope ← bindKey d scope lineRec.x
      let lineBody ← transTerm d lvlEnv (.dim :: kinds) innerScope lineRec.z
      let revLine := lineBody.dsubst fun | 0 => .neg (.var 0) | n + 1 => .var (n + 1)
      pure (T, Tm.lineEquiv revLine)
  else
    let f ← transTerm d lvlEnv kinds scope r.y
    let l1 ← liftD (d.record r.z)
    if l1.tag != 53 then failF2 s!"invalid equiv links at {addr}"
    let g ← transTerm d lvlEnv kinds scope l1.x
    let l2 ← liftD (d.record l1.y)
    if l2.tag != 53 then failF2 s!"invalid equiv links at {addr}"
    let s ← transTerm d lvlEnv kinds scope l2.x
    let l3 ← liftD (d.record l2.y)
    if l3.tag != 53 then failF2 s!"invalid equiv links at {addr}"
    let c ← transTerm d lvlEnv kinds scope l3.x
    let l4 ← liftD (d.record l3.y)
    if l4.tag != 53 then failF2 s!"invalid equiv links at {addr}"
    let dProof ← transTerm d lvlEnv kinds scope l4.x
    pure (T, mkKubusEquiv T A f g s c dProof)

partial def transGlueSides (d : Dump) (lvlEnv : List (Nat × Nat)) (kinds : List VarKind)
    (scope : List Nat) (A : Tm) (addr : Nat) : F2M (List (I × Tm × Tm)) := nestF2 do
  stepF2
  if addr == 0 then return []
  let r ← liftD (d.record addr)
  if r.tag != 61 then failF2 s!"expected side (61) at {addr}"
  let φ ← transDim d kinds scope r.x
  let (T, e) ← transEquiv d lvlEnv kinds scope A r.y
  pure ((φ, T, e) :: (← transGlueSides d lvlEnv kinds scope A r.z))

partial def transGluePoints (d : Dump) (lvlEnv : List (Nat × Nat)) (kinds : List VarKind)
    (scope : List Nat) (addr : Nat) : F2M (List (I × Tm)) := nestF2 do
  stepF2
  if addr == 0 then return []
  let r ← liftD (d.record addr)
  if r.tag != 61 then failF2 s!"expected point side (61) at {addr}"
  let φ ← transDim d kinds scope r.x
  let pt ← transTerm d lvlEnv kinds scope r.y
  pure ((φ, pt) :: (← transGluePoints d lvlEnv kinds scope r.z))

partial def transHcompSides (d : Dump) (lvlEnv : List (Nat × Nat)) (kinds : List VarKind)
    (scope : List Nat) (key addr : Nat) : F2M (List (I × Tm)) := nestF2 do
  stepF2
  if addr == 0 then return []
  let r ← liftD (d.record addr)
  if r.tag != 61 then failF2 s!"expected tube side (61) at {addr}"
  let φ ← transDim d kinds scope r.x
  let innerScope ← bindKey d scope key
  let u ← transTerm d lvlEnv (.dim :: kinds) innerScope r.y
  pure ((φ, u) :: (← transHcompSides d lvlEnv kinds scope key r.z))

partial def transTerm (d : Dump) (lvlEnv : List (Nat × Nat)) (kinds : List VarKind)
    (scope : List Nat) (addr : Nat) : F2M Tm := nestF2 do
  stepF2
  let (headAddr, rawArgs, rawDims) ← pappSpine d addr
  let st ← get
  -- 1. Check monomorphic registered `data` / `ctor`
  if let some g := st.globals[headAddr]? then
    match g with
    | .dataConst dIdx decl =>
      if rawDims.isEmpty then
        let args' ← rawArgs.mapM (transTerm d lvlEnv kinds scope)
        return ← etaData dIdx decl args'
    | .ctorConst dIdx cIdx ddecl cdecl =>
      if rawArgs.length ≤ ddecl.params.length + cdecl.args.length && rawDims.length ≤ cdecl.dims then
        let args' ← rawArgs.mapM (transTerm d lvlEnv kinds scope)
        let dims' ← rawDims.mapM (transDim d kinds scope)
        return ← etaCtor dIdx cIdx ddecl cdecl args' dims'
    | _ => pure ()
  -- 2. Check level-polymorphic opaque (`67`) applied to concrete levels
  if let some po := st.polyOpaques[headAddr]? then
    if rawArgs.length ≥ po.nLvl then
      let lvls ← (rawArgs.take po.nLvl).mapM (transLvl d lvlEnv)
      let idx ← monoOpaque d headAddr po lvls
      let remArgs ← (rawArgs.drop po.nLvl).mapM (transTerm d lvlEnv kinds scope)
      let dims' ← rawDims.mapM (transDim d kinds scope)
      let t0 := Tm.apps (.const idx) remArgs
      return dims'.foldl (fun acc r => .papp acc r) t0
    else noRuleF2 "partially level-applied polymorphic opaque is outside F2"
  -- 3. Check level-polymorphic sum (`49`) applied to concrete levels
  if let some ps := st.polySums[headAddr]? then
    if rawArgs.length ≥ ps.nLvl && rawDims.isEmpty then
      let lvls ← (rawArgs.take ps.nLvl).mapM (transLvl d lvlEnv)
      let (dIdx, ddecl, _) ← monoSum d ps lvls
      let remArgs ← (rawArgs.drop ps.nLvl).mapM (transTerm d lvlEnv kinds scope)
      return ← etaData dIdx ddecl remArgs
    else noRuleF2 "partially level-applied polymorphic sum is outside F2"
  -- 4. Check constructor (`50`) of a level-polymorphic sum applied to concrete levels
  if let some (sumAddr, cIdx) := st.polyCtorOwner[headAddr]? then
    if let some ps := st.polySums[sumAddr]? then
      if rawArgs.length ≥ ps.nLvl then
        let lvls ← (rawArgs.take ps.nLvl).mapM (transLvl d lvlEnv)
        let (dIdx, ddecl, ctors) ← monoSum d ps lvls
        let some cdecl := ctors[cIdx]? | failF2 "internal polymorphic ctor index"
        let remArgs := rawArgs.drop ps.nLvl
        if remArgs.length ≤ ddecl.params.length + cdecl.args.length && rawDims.length ≤ cdecl.dims then
          let args' ← remArgs.mapM (transTerm d lvlEnv kinds scope)
          let dims' ← rawDims.mapM (transDim d kinds scope)
          return ← etaCtor dIdx cIdx ddecl cdecl args' dims'
      else noRuleF2 "partially level-applied polymorphic constructor is outside F2"
  let r ← liftD (d.record addr)
  match r.tag with
  | 1 =>
    match lookupTm kinds scope addr with
    | some j => pure (.var j)
    | none => failF2 s!"variable {addr} out of scope"
  | 2 =>
    let n ← liftD (d.natAt r.x)
    if r.y < 3 then
      if n ≤ 64 then pure (F2.u32Lit n)
      else noRuleF2 "large u32 literal in F2 bridge"
    else if (← liftD (d.record r.y)).tag == 34 then
      if n ≤ 64 then pure (F2.natLit n)
      else noRuleF2 "large nat literal in F2 bridge"
    else
      if n ≤ 64 then pure (F2.u32Lit n)
      else noRuleF2 "large u32 literal in F2 bridge"
  | 3 => pure (.univ (← transLvl d lvlEnv r.x))
  | 4 => noRuleF2 "level type is outside F2"
  | 5 => pure U32Ty
  | 6 => pure BoolTy
  | 7 => pure btrue
  | 8 => pure bfalse
  | 34 => pure NatTy
  | 35 => noRuleF2 "usage type is outside F2"
  | 10 =>
    let argR ← liftD (d.record r.y)
    if argR.tag == 15 || argR.tag == 16 then noRuleF2 "level application is outside F2"
    pure (.app (← transTerm d lvlEnv kinds scope r.x) (← transTerm d lvlEnv kinds scope r.y))
  | 11 =>
    let codR ← liftD (d.record r.z)
    if codR.tag == 94 then noRuleF2 "effect rows are outside F2"
    let dom ← transTerm d lvlEnv kinds scope r.y
    let inner ← bindKey d scope r.x
    pure (.pi dom (← transTerm d lvlEnv (.tm :: kinds) inner r.z))
  | 17 => noRuleF2 "level polymorphism is outside F2"
  | 12 =>
    let domR ← liftD (d.record r.y)
    if domR.tag == 4 then noRuleF2 "level lambda is outside F2"
    let dom ← transTerm d lvlEnv kinds scope r.y
    let inner ← bindKey d scope r.x
    pure (.lam dom (← transTerm d lvlEnv (.tm :: kinds) inner r.z))
  | 46 =>
    let dom ← transTerm d lvlEnv kinds scope r.y
    let inner ← bindKey d scope r.x
    pure (.sigma dom (← transTerm d lvlEnv (.tm :: kinds) inner r.z))
  | 47 =>
    pure (.pair (← transTerm d lvlEnv kinds scope r.x) (← transTerm d lvlEnv kinds scope r.y))
  | 48 =>
    if r.y == 0 then pure (.fst (← transTerm d lvlEnv kinds scope r.x))
    else if r.y == 1 then pure (.snd (← transTerm d lvlEnv kinds scope r.x))
    else failF2 s!"projection index {r.y} out of range"
  | 36 =>
    if r.z == 0 then
      if r.x == 0 then
        let a ← transTerm d lvlEnv kinds scope r.y
        pure (.plam a.dshift)
      else failF2 s!"malformed path at {addr}"
    else
      let a ← transTerm d lvlEnv kinds scope r.y
      let b ← transTerm d lvlEnv kinds scope r.z
      let cR ← liftD (d.record r.x)
      if cR.tag == 64 then
        if cR.y != 0 then failF2 "line of types with a face"
        let inner ← bindKey d scope cR.x
        let line ← transTerm d lvlEnv (.dim :: kinds) inner cR.z
        pure (.path line a b)
      else
        let c ← transTerm d lvlEnv kinds scope r.x
        pure (.path c.dshift a b)
  | 64 =>
    let inner ← bindKey d scope r.x
    pure (.plam (← transTerm d lvlEnv (.dim :: kinds) inner r.z))
  | 65 =>
    let p ← transTerm d lvlEnv kinds scope r.x
    let dim ← transDim d kinds scope r.z
    pure (.papp p dim)
  | 76 =>
    let lineR ← liftD (d.record r.x)
    if lineR.tag != 64 || lineR.y != 0 then failF2 s!"invalid transport line at {addr}"
    let face ← transDim d kinds scope r.y
    let inner ← bindKey d scope lineR.x
    let line ← transTerm d lvlEnv (.dim :: kinds) inner lineR.z
    let x ← transTerm d lvlEnv kinds scope r.z
    pure (.transp line face x)
  | 77 =>
    let A ← transTerm d lvlEnv kinds scope r.x
    let tubeR ← liftD (d.record r.y)
    if tubeR.tag != 78 then failF2 s!"invalid comp tube at {addr}"
    let sides ← transHcompSides d lvlEnv kinds scope tubeR.x tubeR.z
    let (φ, u) := combineHcompSides sides
    let base ← transTerm d lvlEnv kinds scope r.z
    pure (.hcomp A φ u base)
  | 84 =>
    let A ← transTerm d lvlEnv kinds scope r.x
    let sides ← transGlueSides d lvlEnv kinds scope A r.z
    let (φ, T, e) := combineGlueSides sides
    pure (.glue A φ T e)
  | 86 =>
    let base ← transTerm d lvlEnv kinds scope r.x
    let tyR ← liftD (d.record r.y)
    if tyR.tag != 84 then failF2 s!"glue element type is not Glue at {addr}"
    let A ← transTerm d lvlEnv kinds scope tyR.x
    let gSides ← transGlueSides d lvlEnv kinds scope A tyR.z
    let (_, _, e) := combineGlueSides gSides
    let pts ← transGluePoints d lvlEnv kinds scope r.z
    let (φ, t) := combineSplit pts
    pure (.glueEl φ e t base)
  | 87 =>
    let g ← transTerm d lvlEnv kinds scope r.x
    let A ← transTerm d lvlEnv kinds scope r.y
    let gSides ← transGlueSides d lvlEnv kinds scope A r.z
    let (φ, _, e) := combineGlueSides gSides
    pure (.unglue φ e g)
  | 39 =>
    modify fun st => { st with usedPelim := true }
    let m ← transTerm d lvlEnv kinds scope r.x
    let b ← transTerm d lvlEnv kinds scope r.y
    let p ← transTerm d lvlEnv kinds scope r.z
    let pR ← liftD (d.record r.z)
    let isSyntacticRefl := pR.tag == 36 && pR.z == 0 && pR.x == 0
    let phi : I := if isSyntacticRefl then .one else .zero
    let pAt := Tm.papp p.dshift (.var 0)
    let pSeg := Tm.plam (.papp p.dshift.dshift (.and (.var 1) (.var 0)))
    let line := match m.dshift with
      | .lam _ (.lam _ body) => body.subst (fun | 0 => pSeg | 1 => pAt | n + 2 => .var n) I.var
      | m' => Tm.apps m' [pAt, pSeg]
    pure (.transp line phi b)
  | 79 =>
    let lk ← liftD (d.record r.y)
    if lk.tag != 53 || lk.z != 0 then failF2 s!"invalid bool cases at {addr}"
    let mot ← transTerm d lvlEnv kinds scope r.x
    let noB ← transTerm d lvlEnv kinds scope lk.x
    let yesB ← transTerm d lvlEnv kinds scope lk.y
    let tgt ← transTerm d lvlEnv kinds scope r.z
    let motBody := match mot with | .lam _ body => body | _ => Tm.app mot.shift (.var 0)
    pure (.elim boolIdx .tnil motBody (.tcons noB (.tcons yesB .tnil)) tgt)
  | 71 =>
    let lk ← liftD (d.record r.y)
    if lk.tag != 53 then failF2 s!"invalid natrec at {addr}"
    let mot ← transTerm d lvlEnv kinds scope r.x
    let zeroB ← transTerm d lvlEnv kinds scope lk.x
    let stepB ← transTerm d lvlEnv kinds scope lk.y
    let tgt ← transTerm d lvlEnv kinds scope r.z
    let motBody := match mot with | .lam _ body => body | _ => Tm.app mot.shift (.var 0)
    pure (.elim natIdx .tnil motBody (.tcons zeroB (.tcons stepB .tnil)) tgt)
  | 68 =>
    let prod ← transTerm d lvlEnv kinds scope r.x
    let coeff ← transTerm d lvlEnv kinds scope r.y
    let rest ← transTerm d lvlEnv kinds scope r.z
    pure (.app (.app (.const addIdx) (.app (.app (.const mulIdx) prod) coeff)) rest)
  | 69 =>
    pure (.app (.app (.const mulIdx) (← transTerm d lvlEnv kinds scope r.x))
      (← transTerm d lvlEnv kinds scope r.y))
  | 70 =>
    pure (leApp (← transTerm d lvlEnv kinds scope r.x) (← transTerm d lvlEnv kinds scope r.y))
  | 72 | 73 | 74 | 75 => noRuleF2 "Lyren arithmetic/order proof is outside F2 bridge (use F1)"
  | 51 =>
    let motL ← liftD (d.record r.x)
    if motL.tag != 53 || motL.y != 0 then noRuleF2 "mutual inductive elimination is outside F2"
    let sumAddr := motL.z
    let motFn ← transTerm d lvlEnv kinds scope motL.x
    let mut mAddr := r.y
    let mut mTerms : List Tm := []
    let mut fuel := d.recs.size + 1
    while mAddr >= 3 && fuel > 0 do
      fuel := fuel - 1
      let mr ← liftD (d.record mAddr)
      if mr.tag != 53 then failF2 s!"invalid method link at {mAddr}"
      mTerms := mTerms ++ [← transTerm d lvlEnv kinds scope mr.x]
      mAddr := mr.y
    let tgt ← transTerm d lvlEnv kinds scope r.z
    let motR ← liftD (d.record motL.x)
    let (dIdx, ddecl, ps) ← match (← get).globals[sumAddr]? with
      | some (.dataConst dIdx ddecl) =>
        let ps ← if ddecl.params.isEmpty then pure ([] : List Tm)
          else if motR.tag == 12 then
            let (h, pAddrs) ← appSpine d motR.y
            if h != sumAddr || pAddrs.length != ddecl.params.length then
              noRuleF2 "cannot extract sum parameters from motive in F2 bridge"
            pAddrs.mapM (transTerm d lvlEnv kinds scope)
          else noRuleF2 "non-lambda motive on parameterized sum in F2 bridge"
        pure (dIdx, ddecl, ps)
      | _ =>
        match (← get).polySums[sumAddr]? with
        | some psum =>
          if motR.tag != 12 then noRuleF2 "non-lambda motive on polymorphic sum in F2 bridge"
          let (h, allAddrs) ← appSpine d motR.y
          if h != sumAddr || allAddrs.length < psum.nLvl then
            noRuleF2 "cannot extract level arguments from motive in F2 bridge"
          let lvls ← (allAddrs.take psum.nLvl).mapM (transLvl d lvlEnv)
          let (dIdx, ddecl, _) ← monoSum d psum lvls
          let pAddrs := allAddrs.drop psum.nLvl
          if pAddrs.length != ddecl.params.length then
            noRuleF2 "cannot extract sum parameters from motive in F2 bridge"
          let ps ← pAddrs.mapM (transTerm d lvlEnv kinds scope)
          pure (dIdx, ddecl, ps)
        | none => noRuleF2 "induction over non-F2 sum"
    if mTerms.length != ddecl.ctors.length then failF2 "method count mismatch"
    let motBody := match motFn with | .lam _ body => body | _ => Tm.app motFn.shift (.var 0)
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
        if cdecl.args.length == 0 then
          branches := branches ++ [.plam (.papp m.dshift (.var 0))]
        else if cdecl.args.length == 1 then
          match cdecl.args[0]? with
          | some (Arg.point rawDom) =>
            let dom := rawDom.substList ps.reverse
            branches := branches ++ [.lam dom (.plam (.papp (.app (m.wkN 1 1) (.var 0)) (.var 0)))]
          | _ => noRuleF2 "complex HIT eliminator branch is outside F2 bridge"
        else noRuleF2 "complex HIT eliminator branch is outside F2 bridge"
      else noRuleF2 "complex inductive eliminator branch is outside F2 bridge"
    pure (.elim dIdx (Tm.ofList ps) motBody (Tm.ofList branches) tgt)
  | 49 | 50 | 67 =>
    match (← get).globals[addr]? with
    | some (.defConst idx) => pure (.const idx)
    | some (.dataConst dIdx decl) => etaData dIdx decl []
    | some (.ctorConst dIdx cIdx ddecl cdecl) => etaCtor dIdx cIdx ddecl cdecl [] []
    | none => failF2 s!"unbound constant {addr}"
  | tag => failF2 s!"unexpected record tag {tag} at {addr}"

end

/-! ## Translating an entire dump into F2 declarations -/

private def translateMonoSum (d : Dump) (r : Rec) : F2M Unit := do
  let members := membersOf d r
  if members.length != 1 then noRuleF2 "mutual inductive group is outside F2 bridge"
  if r.y < 3 then failF2 "sum without constructors"
  let ctors ← liftM (constructorsFrom r.y)
  let np := r.marks
  let (params, _, _, remFam) ← peelParams d [] [] [] np r.x
  let famEnd ← liftD (d.record remFam)
  let level ← match famEnd.tag with
    | 3 => transLvl d [] famEnd.x
    | 11 => noRuleF2 "indexed inductive family is outside F2 bridge"
    | _ => failF2 "sum family does not end in a universe"
  let dIdx := f2Prelude.length + (← get).decls.length
  let mut curDecl : DataDecl := { level, params, ctors := [] }
  modify fun st => { st with
    decls := st.decls ++ [.data curDecl]
    globals := st.globals.insert r.addr (.dataConst dIdx curDecl)
  }
  let mut ctorList : List Ctor := []
  let mut cIdx := 0
  for c in ctors do
    let (_, cKinds, cScope, cBody) ← peelParams d [] [] [] np c.y
    let (args, dims, bnd) ← parseCtorBody d [] r.addr dIdx 0 np cKinds cScope cBody
    let cdecl : Ctor := { args, dims, bnd }
    ctorList := ctorList ++ [cdecl]
    curDecl := { level, params, ctors := ctorList }
    let declSlot := dIdx - f2Prelude.length
    modify fun st => { st with
      decls := st.decls.set declSlot (.data curDecl)
      globals := (st.globals.insert r.addr (.dataConst dIdx curDecl)).insert
        c.addr (.ctorConst dIdx cIdx curDecl cdecl)
    }
    cIdx := cIdx + 1

def translateDumpM (d : Dump) : M (List Entry × Bool) := do
  for r in d.recs do
    if let some field := looseField d r then
      fail s!"a field of the record at {r.addr} names no record: {field}"
  for r in d.recs do
    let obliged := r.tag == 31 || r.tag == 32 || r.tag == 49 || r.tag == 67
    if obliged != (r.obligation != 0) || (obliged && r.obligation != r.tag) then
      fail s!"the record at {r.addr} has a wrong obligation"
  let act : F2M (List Entry × Bool) := do
    let mut emittedMono := false
    for r in d.recs do
      match r.tag with
      | 31 =>
        let entry ← liftD (d.record r.y)
        if entry.tag != 19 then failF2 "a declaration without a value and a type"
        let claimR ← liftD (d.record entry.y)
        if claimR.tag == 4 then noRuleF2 "level definition is outside F2"
        if claimR.tag == 29 then noRuleF2 "two-clause definition is outside F2"
        if claimR.tag == 17 then
          -- Non-opaque level-polymorphic definitions are inlined by Lyren at every concrete call site.
          pure ()
        else
          let valR ← liftD (d.record entry.x)
          if claimR.tag == 5 && valR.tag == 2 && valR.y != 0 then
            failF2 "a numeral with a mark is no u32"
          let ty ← transTerm d [] [] [] entry.y
          let body ← transTerm d [] [] [] entry.x
          modify fun st => { st with decls := st.decls ++ [Entry.defn body ty] }
          emittedMono := true
      | 67 =>
        if r.x == 0 then failF2 "an assumption: an opaque definition without a body"
        let nLvl ← countLeadingSchemas d r.y
        if nLvl > 0 then
          modify fun st => { st with
            polyOpaques := st.polyOpaques.insert r.addr { nLvl, tyAddr := r.y, valAddr := r.x }
          }
        else
          let ty ← transTerm d [] [] [] r.y
          let body ← transTerm d [] [] [] r.x
          let st ← get
          let idx := f2Prelude.length + st.decls.length
          set { st with
            decls := st.decls ++ [Entry.defn body ty]
            globals := st.globals.insert r.addr (.defConst idx)
          }
          emittedMono := true
      | 49 =>
        let nLvl ← countLeadingSchemas d r.x
        if nLvl > 0 then
          if r.y < 3 then failF2 "sum without constructors"
          let ctors ← liftM (constructorsFrom r.y)
          modify fun st =>
            let owners := (ctors.zipIdx).foldl
              (fun acc (c, i) => acc.insert c.addr (r.addr, i)) st.polyCtorOwner
            { st with
              polySums := st.polySums.insert r.addr { r, nLvl }
              polyCtorOwner := owners
            }
        else
          translateMonoSum d r
          emittedMono := true
      | _ => pure ()
    if !emittedMono then
      noRuleF2 "unit has only level-polymorphic declarations"
    let st ← get
    pure (st.decls, st.usedPelim)
  let (res, _) ← act.run {}
  pure res

/-- Translate an exported Lyren dump `d` into `f2Prelude ++ decls` and verify it with
    `LyrenSoundness.F2.checkUnit` (`KubusCore.Kernel.checkSig`). -/
def verifyDump (d : Dump) (recheckFuel : Nat := 20000000) : F2Verdict :=
  match translateDumpM d { fuel := recheckFuel, dump := d } with
  | .error (.unsupported why) _ => .unsupported why
  | .error (.invalid why) _ => .rejected why
  | .error .limit _ => .limit
  | .ok (decls, usedPelim) _ =>
    match F2.checkUnit decls with
    | .ok wf => .verified decls wf
    | .error why =>
      if (why.splitOn "fuel").length > 1 then .limit
      else if (why.splitOn "parameter type larger than the inductive type").length > 1 then
        .unsupported "sum parameter universe exceeds sum universe (outside Kubus F2)"
      else if (why.splitOn "exceeds the maximum 4").length > 1 then
        .unsupported "universe level exceeds Kubus maxLevel (4)"
      else if usedPelim && (why.splitOn "not convertible").length > 1 &&
          (why.splitOn "(transp ").length > 1 then
        .unsupported "path induction requires strict refl computation (outside Kubus F2)"
      else .rejected why

end Recheck.F2Bridge
