import Recheck.Check
import LyrenSoundness.F1.Checker

/-!
# Bridge from `Recheck` (Lyren's exported arena) to `LyrenSoundness.F1`

Translates an exported Lyren unit (`Recheck.Dump`) into an F1 signature
(`LyrenSoundness.F1.Sig`) and runs the verified checker `LyrenSoundness.F1.checkUnit`.

The translation itself is untrusted: `F1.checkUnit` verifies the resulting `F1.Sig` from
scratch and produces a Lean proof `PLift (LyrenSoundness.F1.WfUnit sig)`. By
`LyrenSoundness.F1.consistent_le`, any unit returning `.verified sig h` has no closed term
proving `1 ≤ 0`.
-/

namespace Recheck.F1Bridge

open LyrenSoundness
open KubusCore (I maxLevel)

/-! ## Bridge outcome and soundness theorem -/

inductive F1Verdict where
  /-- The translated F1 unit passed the verified checker, yielding a derivation `WfUnit sig`. -/
  | verified (sig : F1.Sig) (wf : PLift (F1.WfUnit sig))
  /-- The unit uses a construct outside F1 (level polymorphism, effects, Glue, HITs, etc.). -/
  | unsupported (why : String)
  /-- The unit is invalid or rejected by the verified F1 checker. -/
  | rejected (why : String)
  /-- Fuel exhausted during translation or checking. -/
  | limit

/-- Soundness of the bridge: whenever `verifyDump` returns `.verified sig h`, no closed
    term in `sig` proves `1 ≤ 0`. -/
theorem verifyDump_consistent {sig : F1.Sig} {h : PLift (F1.WfUnit sig)}
    (t : F1.Tm) : ¬ F1.HasTy sig 0 .one [] t (.le (.natLit 1) (.natLit 0)) :=
  F1.consistent_le h.down t

/-! ## Scope tracking and global address map -/

private inductive VarKind where
  | tm
  | dim
  deriving BEq, Repr

private def lookupTmIdx (kinds : List VarKind) (i : Nat) : Option Nat :=
  go kinds i 0
where
  go : List VarKind → Nat → Nat → Option Nat
    | [], _, _ => none
    | .tm :: _, 0, acc => some acc
    | .dim :: _, 0, _ => none
    | .tm :: rest, n + 1, acc => go rest n (acc + 1)
    | .dim :: rest, n + 1, acc => go rest n acc

private def lookupDimIdx (kinds : List VarKind) (i : Nat) : Option Nat :=
  go kinds i 0
where
  go : List VarKind → Nat → Nat → Option Nat
    | [], _, _ => none
    | .dim :: _, 0, acc => some acc
    | .tm :: _, 0, _ => none
    | .dim :: rest, n + 1, acc => go rest n (acc + 1)
    | .tm :: rest, n + 1, acc => go rest n acc

private inductive F1Global where
  | defConst (idx : Nat)
  | dataConst (idx : Nat) (decl : F1.DataDecl)
  | ctorConst (dataIdx ctorIdx : Nat) (dataDecl : F1.DataDecl) (ctorDecl : F1.CtorDecl)

private structure TransEnv where
  globals : Std.HashMap Nat F1Global := {}
  /-- When `true`, plain `path A a b` maps to cubical `PathP` (for units using `plam`/`papp`
      without `pelim`); when `false`, plain `path A a b` maps to `Id A a b`. -/
  pathAsCubical : Bool := false
  /-- Dedicated opaque `Usage` data type index when the unit mentions `usage` (tag 35). -/
  usageIdx : Option Nat := none

/-! ## Pre-scan for path mode (`Id` vs `PathP`) -/

private partial def scanTerm : Term → Bool × Bool
  | .plam _ body =>
    let (_, pe) := scanTerm body
    (true, pe)
  | .papp p l r _ =>
    let (_, pe1) := scanTerm p
    let (_, pe2) := scanTerm l
    let (_, pe3) := scanTerm r
    (true, pe1 || pe2 || pe3)
  | .pelim m d p =>
    let (c1, _) := scanTerm m
    let (c2, _) := scanTerm d
    let (c3, _) := scanTerm p
    (c1 || c2 || c3, true)
  | .tr line _ x =>
    let (c1, pe1) := scanTerm line
    let (c2, pe2) := scanTerm x
    (c1 || c2, pe1 || pe2)
  | .comp a sides x =>
    let (c1, pe1) := scanTerm a
    let (c2, pe2) := scanTerm x
    sides.foldl (fun (c, pe) (_, u) =>
      let (cu, peu) := scanTerm u
      (c || cu, pe || peu)) (c1 || c2, pe1 || pe2)
  | .pi _ d c | .sig _ d c | .lam d c | .app d c | .add d c | .mul d c | .order d c
  | .joint d c | .scaled d c | .refuted d c =>
    let (c1, pe1) := scanTerm d
    let (c2, pe2) := scanTerm c
    (c1 || c2, pe1 || pe2)
  | .pair a b ty | .path a b ty =>
    let (c1, pe1) := scanTerm a
    let (c2, pe2) := scanTerm b
    let (c3, pe3) := scanTerm ty
    (c1 || c2 || c3, pe1 || pe2 || pe3)
  | .proj p _ | .refl p => scanTerm p
  | .bound o none => scanTerm o
  | .bound o (some g) =>
    let (c1, pe1) := scanTerm o
    let (c2, pe2) := scanTerm g
    (c1 || c2, pe1 || pe2)
  | .cases m n y b | .natrec m n y b =>
    let (c1, pe1) := scanTerm m
    let (c2, pe2) := scanTerm n
    let (c3, pe3) := scanTerm y
    let (c4, pe4) := scanTerm b
    (c1 || c2 || c3 || c4, pe1 || pe2 || pe3 || pe4)
  | .ind ms meths tgt =>
    let init := scanTerm tgt
    let r1 := ms.foldl (fun (c, pe) (m, _) =>
      let (cm, pem) := scanTerm m; (c || cm, pe || pem)) init
    meths.foldl (fun (c, pe) m =>
      let (cm, pem) := scanTerm m; (c || cm, pe || pem)) r1
  | .pirow d c row =>
    let (c1, pe1) := scanTerm d
    let (c2, pe2) := scanTerm c
    row.foldl (fun (c, pe) (_, h) =>
      match h with
      | some t => let (ct, pet) := scanTerm t; (c || ct, pe || pet)
      | none => (c, pe)) (c1 || c2, pe1 || pe2)
  | _ => (false, false)

/-! ## Dimension and level translation -/

private def transAtom (kinds : List VarKind) : Nat × Bool → M I
  | (i, pos) =>
    match lookupDimIdx kinds i with
    | some d => pure (if pos then .var d else .neg (.var d))
    | none => fail "dimension variable out of scope"

private def transCell (kinds : List VarKind) : List (Nat × Bool) → M I
  | [] => pure .one
  | [a] => transAtom kinds a
  | a :: rest => do pure (.and (← transAtom kinds a) (← transCell kinds rest))

private def transDim (kinds : List VarKind) : DimT → M I
  | [] => pure .zero
  | [c] => transCell kinds c
  | c :: rest => do pure (.or (← transCell kinds c) (← transDim kinds rest))

private def transLvl : Lvl → M Nat
  | .const n =>
    if n ≤ maxLevel then pure n
    else noRule s!"universe level {n} exceeds F1 maxLevel ({maxLevel})"
  | .var _ _ => noRule "level polymorphism is outside F1"
  | .max a b => do pure (Nat.max (← transLvl a) (← transLvl b))

private def transSLvl (l : SLvl) : M Nat := do
  if !l.vars.isEmpty then noRule "level polymorphism is outside F1"
  if l.const ≤ maxLevel then pure l.const
  else noRule s!"universe level {l.const} exceeds F1 maxLevel ({maxLevel})"

/-! ## Helper: type-annotated wrapper for checking-only F1 terms (`pair`, `plam`) -/

private def wrapAnnot (ty tm : F1.Tm) : F1.Tm :=
  .app (.lam ty (.var 0)) tm

private def combineSides : List (I × F1.Tm) → I × F1.Tm
  | [] => (.zero, .abort)
  | [(φ, u)] => (φ, u)
  | (φ, u) :: rest =>
    let (ψ, v) := combineSides rest
    (.or φ ψ, .split φ.shift u ψ.shift v)

/-! ## Helper: eta-permutation wrapper for inductive methods with `numRec ≥ 2` -/

private def peelPiDomains : Nat → F1.Tm → Option (List F1.Tm)
  | 0, _ => some []
  | n + 1, .pi D body => (peelPiDomains n body).map (D :: ·)
  | _ + 1, _ => none

private def wrapLams : List F1.Tm → F1.Tm → F1.Tm
  | [], body => body
  | D :: rest, body => .lam D (wrapLams rest body)

/-- Reorder a Lyren method (`nr..., r_0, ih_0, r_1, ih_1, ...`) into an F1 method
    (`nr..., r_0, r_1, ..., ih_0, ih_1, ...`) when `numRec ≥ 2`. -/
private def permuteMethod (dIdx cIdx : Nat) (ps : F1.TmList) (cdecl : F1.CtorDecl)
    (motive method : F1.Tm) : M F1.Tm := do
  let q := cdecl.nonRec.length
  let m := cdecl.numRec
  if m ≤ 1 then return method
  let total := q + m + m
  let mt := F1.methodType dIdx cIdx ps cdecl motive
  let some doms := peelPiDomains total mt
    | fail "internal: methodType has fewer Pis than expected"
  let nrVars : List F1.Tm := (List.range q).map fun j => .var (total - 1 - j)
  let recIhVars : List F1.Tm := (List.range m).flatMap fun i =>
    [.var (2 * m - 1 - i), .var (m - 1 - i)]
  let args := F1.TmList.ofList (nrVars ++ recIhVars)
  pure (wrapLams doms (F1.Tm.apps (method.shiftBy total) args))

/-! ## Helper: eta-expand partially applied `data` / `ctor` -/

private def etaData (dIdx : Nat) (decl : F1.DataDecl) (ps : List F1.Tm) : M F1.Tm := do
  let k := ps.length
  let n := decl.params.length
  if k == n then
    return .data dIdx (F1.TmList.ofList ps)
  else if k > n then
    fail "data type applied to too many parameters"
  else
    -- Substitute the `k` supplied params into the remaining `n - k` param telescope types
    let remTele := ps.foldl (fun tele a => F1.instTele a tele) decl.params
    let rem := n - k
    let psShifted := ps.map (·.shiftBy rem)
    let vars := (List.range rem).map fun j => F1.Tm.var (rem - 1 - j)
    return wrapLams remTele (.data dIdx (F1.TmList.ofList (psShifted ++ vars)))

private def etaCtor (dIdx cIdx : Nat) (ddecl : F1.DataDecl) (cdecl : F1.CtorDecl)
    (args : List F1.Tm) : M F1.Tm := do
  let n := ddecl.params.length
  let q := cdecl.nonRec.length
  let m := cdecl.numRec
  let total := n + q + m
  let k := args.length
  if k == total then
    let ps := F1.TmList.ofList (args.take n)
    let cargs := F1.TmList.ofList (args.drop n)
    return .ctor dIdx cIdx ps cargs
  else if k > total then
    fail "constructor applied to too many arguments"
  else
    -- Build the full telescope of `params ++ nonRec ++ m copies of data`
    let psVars := F1.varListRev q n
    let D0 := F1.Tm.data dIdx psVars
    let recTele := (List.range m).map fun j => D0.shiftBy j
    let fullTele := ddecl.params ++ cdecl.nonRec ++ recTele
    let remTele := args.foldl (fun tele a => F1.instTele a tele) fullTele
    let rem := total - k
    let argsShifted := args.map (·.shiftBy rem)
    let vars := (List.range rem).map fun j => F1.Tm.var (rem - 1 - j)
    let allArgs := argsShifted ++ vars
    let ps := F1.TmList.ofList (allArgs.take n)
    let cargs := F1.TmList.ofList (allArgs.drop n)
    return wrapLams remTele (.ctor dIdx cIdx ps cargs)

/-! ## Helper: check whether a `Recheck.Term` mentions de Bruijn index `k` -/

private def dimMentions (k : Nat) (r : DimT) : Bool :=
  r.any fun cell => cell.any fun (i, _) => i == k

private partial def mentionsIdx (k : Nat) : Term → Bool
  | .var i => i == k
  | .lvl l => lvlMentions k l
  | .univ l => lvlMentions k l
  | .pi _ d c | .sig _ d c | .lam d c => mentionsIdx k d || mentionsIdx (k + 1) c
  | .pirow d c row =>
    mentionsIdx k d || mentionsIdx (k + 1) c ||
      row.any fun (_, h) => match h with | some t => mentionsIdx (k + 1) t | none => false
  | .app f a | .add f a | .mul f a | .order f a | .joint f a | .scaled f a | .refuted f a =>
    mentionsIdx k f || mentionsIdx k a
  | .pair a b ty | .path a b ty | .pelim a b ty =>
    mentionsIdx k a || mentionsIdx k b || mentionsIdx k ty
  | .proj p _ | .refl p => mentionsIdx k p
  | .plam f b => dimMentions k f || mentionsIdx (k + 1) b
  | .tr line f x => mentionsIdx (k + 1) line || dimMentions k f || mentionsIdx k x
  | .comp a sides x =>
    mentionsIdx k a || mentionsIdx k x ||
      sides.any fun (f, u) => dimMentions k f || mentionsIdx (k + 1) u
  | .papp p l r d => mentionsIdx k p || mentionsIdx k l || mentionsIdx k r || dimMentions k d
  | .cases m n y b | .natrec m n y b =>
    mentionsIdx k m || mentionsIdx k n || mentionsIdx k y || mentionsIdx k b
  | .ind ms meths t =>
    mentionsIdx k t || ms.any (fun (m, _) => mentionsIdx k m) || meths.any (mentionsIdx k)
  | .bound o none => mentionsIdx k o
  | .bound o (some g) => mentionsIdx k o || mentionsIdx k g
  | _ => false
where
  lvlMentions (k : Nat) : Lvl → Bool
    | .const _ => false
    | .var i _ => i == k
    | .max a b => lvlMentions k a || lvlMentions k b

/-! ## Type-directed term translation (`Recheck.Term` → `F1.Tm`) -/

private partial def transTerm (env : TransEnv) (ctx : Ctx) (kinds : List VarKind)
    (_needInfer : Bool) (t : Term) : M F1.Tm := nest do
  step
  -- First check if `t` is an application headed by a registered F1 `data` or `ctor`
  let (head, rawArgs) := headArgs t
  if let .const addr := head then
    match env.globals[addr]? with
    | some (.dataConst dIdx decl) =>
      let args' ← rawArgs.mapM (transTerm env ctx kinds false)
      return ← etaData dIdx decl args'
    | some (.ctorConst dIdx cIdx ddecl cdecl) =>
      let args' ← rawArgs.mapM (transTerm env ctx kinds false)
      return ← etaCtor dIdx cIdx ddecl cdecl args'
    | _ => pure ()
  match t with
  | .var i =>
    match lookupTmIdx kinds i with
    | some j => pure (.var j)
    | none => fail "variable is not a term variable in F1 scope"
  | .lvl _ => noRule "level argument is outside F1"
  | .univ l => pure (.univ (← transLvl l))
  | .levelTy => noRule "level type is outside F1"
  | .u32 => pure .u32
  | .bool => pure .bool
  | .nat => pure .nat
  | .usage =>
    match env.usageIdx with
    | some idx => pure (.data idx .tnil)
    | none => noRule "usage type is outside F1"
  | .tt => pure .btrue
  | .ff => pure .bfalse
  | .num n true => pure (.natLit n)
  | .num n false =>
    if n < 4294967296 then pure (.u32Lit (UInt32.ofNat n))
    else fail "numeral exceeds u32 range"
  | .pi true _ _ => noRule "level polymorphism is outside F1"
  | .pi false d c => do
    let d' ← transTerm env ctx kinds false d
    let dv ← eval ctx.env d
    let (inner, _) := ctx.bind dv
    let c' ← transTerm env inner (.tm :: kinds) false c
    pure (.pi d' c')
  | .pirow _ _ _ => noRule "effect rows are outside F1"
  | .lam d b => do
    if isLevelTy d then noRule "level polymorphism is outside F1"
    let d' ← transTerm env ctx kinds false d
    let dv ← eval ctx.env d
    let (inner, _) := ctx.bind dv
    let b' ← transTerm env inner (.tm :: kinds) false b
    pure (.lam d' b')
  | .app f a => do
    pure (.app (← transTerm env ctx kinds true f) (← transTerm env ctx kinds false a))
  | .sig _ d c => do
    let d' ← transTerm env ctx kinds false d
    let dv ← eval ctx.env d
    let (inner, _) := ctx.bind dv
    let c' ← transTerm env inner (.tm :: kinds) false c
    pure (.sigma d' c')
  | .pair a b ty => do
    let a' ← transTerm env ctx kinds false a
    let b' ← transTerm env ctx kinds false b
    let ty' ← transTerm env ctx kinds false ty
    pure (wrapAnnot ty' (.pair a' b'))
  | .proj p 0 => pure (.fst (← transTerm env ctx kinds true p))
  | .proj p 1 => pure (.snd (← transTerm env ctx kinds true p))
  | .proj _ _ => fail "invalid projection index"
  | .path c a b => do
    let a' ← transTerm env ctx kinds false a
    let b' ← transTerm env ctx kinds false b
    match c with
    | .plam [] line =>
      let (inner, _) := ctx.bind .dimTy
      let line' ← transTerm env inner (.dim :: kinds) false line
      pure (.path line' a' b')
    | .plam _ _ => fail "line of types with a face"
    | _ =>
      let c' ← transTerm env ctx kinds false c
      if env.pathAsCubical then
        pure (.path c'.dshift a' b')
      else
        pure (.idTy c' a' b')
  | .refl a => do
    let a' ← transTerm env ctx kinds false a
    let tyV ← infer ctx a
    let tyT ← quote ctx.size tyV
    let ty' ← transTerm env ctx kinds false tyT
    if env.pathAsCubical then
      pure (wrapAnnot (.path ty'.dshift a' a') (.plam a'.dshift))
    else
      pure (.idRefl ty' a')
  | .plam _ body => do
    if !env.pathAsCubical then
      if !mentionsIdx 0 body then
        -- Constant path `| i -> e` in an `Id`-mode unit corresponds to `idRefl`.
        let valV ← eval (.dim .zero :: ctx.env) body
        let valT ← quote ctx.size valV
        let val' ← transTerm env ctx kinds false valT
        let tyV ← infer ctx valT
        let tyT ← quote ctx.size tyV
        let ty' ← transTerm env ctx kinds false tyT
        return .idRefl ty' val'
      else
        noRule "mixing cubical path lambdas with path induction is outside F1"
    let (inner, _) := ctx.bind .dimTy
    let body' ← transTerm env inner (.dim :: kinds) false body
    let bodyTyV ← infer inner body
    let bodyTyT ← quote inner.size bodyTyV
    let line' ← transTerm env inner (.dim :: kinds) false bodyTyT
    let leftV ← eval (.dim .zero :: ctx.env) body
    let rightV ← eval (.dim .one :: ctx.env) body
    let left' ← transTerm env ctx kinds false (← quote ctx.size leftV)
    let right' ← transTerm env ctx kinds false (← quote ctx.size rightV)
    pure (wrapAnnot (.path line' left' right') (.plam body'))
  | .tr line face x => do
    let (inner, _) := ctx.bind .dimTy
    let line' ← transTerm env inner (.dim :: kinds) false line
    let face' ← transDim kinds face
    let x' ← transTerm env ctx kinds false x
    pure (.transp line' face' x')
  | .comp a sides x => do
    let a' ← transTerm env ctx kinds false a
    let x' ← transTerm env ctx kinds false x
    let (inner, _) := ctx.bind .dimTy
    let sides' ← sides.mapM fun (φ, u) => do
      pure (← transDim kinds φ, ← transTerm env inner (.dim :: kinds) false u)
    let (φ, u) := combineSides sides'
    pure (.hcomp a' φ u x')
  | .papp p _ _ r => do
    if !env.pathAsCubical then
      noRule "mixing cubical path application with path induction is outside F1"
    let p' ← transTerm env ctx kinds true p
    let r' ← transDim kinds r
    pure (.papp p' r')
  | .pelim motive method proof => do
    if env.pathAsCubical then
      noRule "mixing path induction with cubical paths is outside F1"
    let .path line start stop ← infer ctx proof
      | fail "path induction along non-path"
    let carrierV ← carrierAt line (.dim .zero)
    let carrier' ← transTerm env ctx kinds false (← quote ctx.size carrierV)
    let start' ← transTerm env ctx kinds false (← quote ctx.size start)
    let stop' ← transTerm env ctx kinds false (← quote ctx.size stop)
    let motive' ← transTerm env ctx kinds true motive
    let method' ← transTerm env ctx kinds false method
    let proof' ← transTerm env ctx kinds true proof
    pure (.idElim carrier' start' motive' method' stop' proof')
  | .const addr =>
    match env.globals[addr]? with
    | some (.defConst idx) => pure (.const idx)
    | some (.dataConst dIdx decl) => etaData dIdx decl []
    | some (.ctorConst dIdx cIdx ddecl cdecl) => etaCtor dIdx cIdx ddecl cdecl []
    | none => fail s!"unbound global constant @{addr}"
  | .cases motive no yes b => do
    -- Note: Recheck is `cases motive no yes b` (false then true),
    -- whereas F1 is `boolElim P t f b` (true then false).
    pure (.boolElim (← transTerm env ctx kinds true motive)
      (← transTerm env ctx kinds false yes)
      (← transTerm env ctx kinds false no)
      (← transTerm env ctx kinds false b))
  | .ind motives methods target => do
    let [(motive, sumAddr)] := motives
      | noRule "mutual inductive elimination is outside F1"
    let some (.dataConst dIdx ddecl) := env.globals[sumAddr]?
      | noRule "inductive elimination over non-F1 sum"
    let tty ← infer ctx target
    let .neu (.const s) sp := tty | fail "induction over non-sum"
    if s != sumAddr then fail "motive sum does not match target sum"
    let some args := arguments sp | fail "induction over non-sum"
    let nParams := ddecl.params.length
    if args.length != nParams then noRule "indexed inductive elimination is outside F1"
    let psList ← args.mapM fun aV => do transTerm env ctx kinds false (← quote ctx.size aV)
    let ps := F1.TmList.ofList psList
    let motive' ← transTerm env ctx kinds true motive
    let target' ← transTerm env ctx kinds false target
    if methods.length != ddecl.ctors.length then fail "method count mismatch"
    let mut msList : List F1.Tm := []
    for ((m, cdecl), cIdx) in (methods.zip ddecl.ctors).zipIdx do
      let m' ← transTerm env ctx kinds false m
      let mPerm ← permuteMethod dIdx cIdx ps cdecl motive' m'
      msList := msList ++ [mPerm]
    pure (.dataElim dIdx ps motive' (F1.TmList.ofList msList) target')
  | .add a b => pure (.natAdd (← transTerm env ctx kinds false a) (← transTerm env ctx kinds false b))
  | .mul a b => pure (.natMul (← transTerm env ctx kinds false a) (← transTerm env ctx kinds false b))
  | .order x y => pure (.le (← transTerm env ctx kinds false x) (← transTerm env ctx kinds false y))
  | .bound order given => do
    let ordV ← eval ctx.env order
    let .order xV yV := ordV | fail "bound does not state an order"
    let x' ← transTerm env ctx kinds false (← quote ctx.size xV)
    let y' ← transTerm env ctx kinds false (← quote ctx.size yV)
    match given with
    | none => pure (.leRefl x' y')
    | some g => pure (.leBound x' y' (← transTerm env ctx kinds true g))
  | .joint a b => pure (.leAdd (← transTerm env ctx kinds true a) (← transTerm env ctx kinds true b))
  | .scaled a b => do
    let leftTy ← infer ctx a
    let rightTy ← infer ctx b
    let a' ← transTerm env ctx kinds true a
    let b' ← transTerm env ctx kinds true b
    match leftTy, rightTy with
    | .nat, .order _ _ => pure (.leScale a' b')
    | .order _ _, .nat => pure (.leScale b' a')
    | .order _ _, .order _ _ => pure (.leMul a' b')
    | _, _ => fail "scaled applied to non-order / non-nat"
  | .refuted motive proof => do
    let motive' ← transTerm env ctx kinds true motive
    let proof' ← transTerm env ctx kinds true proof
    pure (.leRefute proof' (.app motive' proof'))
  | .natrec motive zero stepFn number => do
    pure (.natElim (← transTerm env ctx kinds true motive)
      (← transTerm env ctx kinds false zero)
      (← transTerm env ctx kinds false stepFn)
      (← transTerm env ctx kinds false number))

/-! ## Translating sum declarations (`49`) -/

private def splitShapes (sumAddr : Nat) : List Shape → M (Nat × Nat)
  | [] => pure (0, 0)
  | .none :: rest => do
    let (q, m) ← splitShapes sumAddr rest
    pure (q + 1, m)
  | .self s :: rest => do
    if s != sumAddr then noRule "mutual recursive constructor is outside F1"
    if rest.any (fun | .self s' => s' != sumAddr | _ => true) then
      noRule "non-recursive argument after recursive argument is outside F1"
    pure (0, 1 + rest.length)
  | .pair _ _ :: _ => noRule "paired recursive constructor argument is outside F1"
  | .fn _ :: _ => noRule "higher-order recursive constructor argument is outside F1"

private partial def peelParams (env : TransEnv) (ctx : Ctx) (kinds : List VarKind) :
    Nat → Term → M (List F1.Tm × Nat × Ctx × List VarKind × Term)
  | 0, t => pure ([], 0, ctx, kinds, t)
  | n + 1, .pi false d c => do
    let dLvl ← transSLvl (← sortOf (← infer ctx d))
    let d' ← transTerm env ctx kinds false d
    let dv ← eval ctx.env d
    let (inner, _) := ctx.bind dv
    let (rest, restLvl, ctx', kinds', body) ← peelParams env inner (.tm :: kinds) n c
    pure (d' :: rest, Nat.max dLvl restLvl, ctx', kinds', body)
  | _ + 1, .pi true _ _ => noRule "level-parameterized sum is outside F1"
  | _ + 1, _ => fail "sum has fewer parameters than declared"

private partial def peelNonRec (env : TransEnv) (ctx : Ctx) (kinds : List VarKind) :
    Nat → Term → M (List F1.Tm)
  | 0, _ => pure []
  | n + 1, .pi false d c => do
    let d' ← transTerm env ctx kinds false d
    let dv ← eval ctx.env d
    let (inner, _) := ctx.bind dv
    let rest ← peelNonRec env inner (.tm :: kinds) n c
    pure (d' :: rest)
  | _ + 1, _ => fail "constructor has fewer non-recursive arguments than expected"

private def translateSum (env : TransEnv) (r : Rec) :
    M (F1.DataDecl × List (Nat × Nat × F1.CtorDecl)) := do
  let d := (← get).dump
  let members := membersOf d r
  if members.length != 1 then noRule "mutual inductive group is outside F1"
  if r.y < 3 then fail "a sum without a list of constructors"
  let ctors ← constructorsFrom r.y
  let family ← liftDM (d.termAt [] r.x)
  let nParams := r.marks
  let (paramsF1, maxParamLvl, pCtx, pKinds, remFam) ← peelParams env {} [] nParams family
  let level ← match remFam with
    | .univ l => transLvl l
    | .pi _ _ _ => noRule "indexed inductive family is outside F1"
    | _ => fail "sum family does not end in a universe"
  if maxParamLvl > level then
    noRule "sum parameter universe exceeds sum universe (outside F1)"
  -- Also register the sum in `Recheck`'s state so `infer`/`eval` work on subsequent decls
  verifySum r
  let .sum famVal _ _ ← global r.addr | fail "sum registration failed"
  let some first := ctors.head? | fail "sum without constructors"
  let mut ctorDecls : List F1.CtorDecl := []
  let mut ctorMeta : List (Nat × Nat × F1.CtorDecl) := []
  let mut cIdx := 0
  for c in ctors do
    let cty ← liftDM (d.termAt [] c.y)
    let (_, inputs) ← openOwn {} famVal cty nParams
    let shapes ← inputShapes r.addr first.x [r.addr] nParams inputs 0
    let (q, m) ← splitShapes r.addr shapes
    -- Peel the `nParams` parameters syntactically to reach the non-rec binders
    let (_, _, _, _, ctorBody) ← peelParams env {} [] nParams cty
    let nonRecF1 ← peelNonRec env pCtx pKinds q ctorBody
    let cdecl : F1.CtorDecl := { nonRec := nonRecF1, numRec := m }
    ctorDecls := ctorDecls ++ [cdecl]
    ctorMeta := ctorMeta ++ [(c.addr, cIdx, cdecl)]
    cIdx := cIdx + 1
  pure ({ level, params := paramsF1, ctors := ctorDecls }, ctorMeta)

/-! ## Translating an entire dump into `F1.Sig` -/

private def prescanDump (d : Dump) : M Bool := do
  let mut hasCubical := false
  let mut hasPelim := false
  for r in d.recs do
    match r.tag with
    | 31 =>
      let entry ← liftDM (d.record r.y)
      if entry.tag == 19 then
        let claim ← liftDM (d.record entry.y)
        if claim.tag != 4 && claim.tag != 29 then
          let (c1, p1) := scanTerm (← liftDM (d.termAt [] entry.x))
          let (c2, p2) := scanTerm (← liftDM (d.termAt [] entry.y))
          hasCubical := hasCubical || c1 || c2
          hasPelim := hasPelim || p1 || p2
    | 67 =>
      if r.x != 0 then
        let (c1, p1) := scanTerm (← liftDM (d.termAt [] r.x))
        let (c2, p2) := scanTerm (← liftDM (d.termAt [] r.y))
        hasCubical := hasCubical || c1 || c2
        hasPelim := hasPelim || p1 || p2
    | 49 =>
      let (c1, p1) := scanTerm (← liftDM (d.termAt [] r.x))
      hasCubical := hasCubical || c1
      hasPelim := hasPelim || p1
    | _ => pure ()
  pure (hasCubical && !hasPelim)

def translateDumpM (d : Dump) : M F1.Sig := do
  -- Record-level integrity checks (same as `Recheck.checkUnit`)
  for r in d.recs do
    if let some field := looseField d r then
      fail s!"a field of the record at {r.addr} names no record: {field}"
  for r in d.recs do
    let obliged := r.tag == 31 || r.tag == 32 || r.tag == 49 || r.tag == 67
    if obliged != (r.obligation != 0) || (obliged && r.obligation != r.tag) then
      fail s!"the record at {r.addr} has a wrong obligation"
  let pathAsCubical ← prescanDump d
  let hasUsage := d.recs.any (·.tag == 35)
  let mut sig : F1.Sig :=
    if hasUsage then [.dataDecl { level := 0, params := [], ctors := [{ nonRec := [], numRec := 0 }] }]
    else []
  let mut env : TransEnv := { pathAsCubical, usageIdx := if hasUsage then some 0 else none }
  for r in d.recs do
    match r.tag with
    | 31 =>
      let entry ← liftDM (d.record r.y)
      if entry.tag != 19 then fail "a declaration without a value and a type"
      let claimRec ← liftDM (d.record entry.y)
      match claimRec.tag with
      | 4 =>
        let _ ← liftDM (d.lvlAt [] entry.x)
        noRule "level definition is outside F1"
      | 29 =>
        noRule "two-clause overloaded definition is outside F1"
      | _ =>
        let valRec ← liftDM (d.record entry.x)
        if claimRec.tag == 5 && valRec.tag == 2 && valRec.y != 0 then
          fail "a numeral with a mark is no u32"
        let claimT ← liftDM (d.termAt [] entry.y)
        if let .pi true _ _ := claimT then
          noRule "level polymorphism is outside F1"
        let valT ← liftDM (d.termAt [] entry.x)
        let lvlV ← sortOf (← infer {} claimT)
        let lvl ← transSLvl lvlV
        let tyF1 ← transTerm env {} [] false claimT
        let bodyF1 ← transTerm env {} [] false valT
        sig := sig ++ [.defDecl tyF1 lvl bodyF1 false]
    | 67 =>
      if r.x == 0 then fail "an assumption: an opaque definition without a body"
      let valRec ← liftDM (d.record r.x)
      let claimRec ← liftDM (d.record r.y)
      if claimRec.tag == 5 && valRec.tag == 2 && valRec.y != 0 then
        fail "a numeral with a mark is no u32"
      let claimT ← liftDM (d.termAt [] r.y)
      if let .pi true _ _ := claimT then
        noRule "level polymorphism is outside F1"
      let valT ← liftDM (d.termAt [] r.x)
      let lvlV ← sortOf (← infer {} claimT)
      let lvl ← transSLvl lvlV
      let tyF1 ← transTerm env {} [] false claimT
      let bodyF1 ← transTerm env {} [] false valT
      let idx := sig.length
      sig := sig ++ [.defDecl tyF1 lvl bodyF1 true]
      -- Register opaque in both `Recheck` globals and `F1` globals
      let tyVal ← eval [] claimT
      modify fun s => { s with globals := s.globals.insert r.addr (.opaque tyVal) }
      env := { env with globals := env.globals.insert r.addr (.defConst idx) }
    | 49 =>
      let dIdx := sig.length
      let (ddecl, ctorMeta) ← translateSum env r
      sig := sig ++ [.dataDecl ddecl]
      let mut g := env.globals.insert r.addr (.dataConst dIdx ddecl)
      for (cAddr, cIdx, cdecl) in ctorMeta do
        g := g.insert cAddr (.ctorConst dIdx cIdx ddecl cdecl)
      env := { env with globals := g }
    | _ => pure ()
  pure sig

/-- Translate an exported Lyren dump `d` into `F1.Sig` and check it with the verified
    F1 checker `LyrenSoundness.F1.checkUnit`. -/
def verifyDump (d : Dump) (recheckFuel : Nat := 20000000) (f1Fuel : Nat := 40) : F1Verdict :=
  match translateDumpM d { fuel := recheckFuel, dump := d } with
  | .error (.unsupported why) _ => .unsupported why
  | .error (.invalid why) _ => .rejected why
  | .error .limit _ => .limit
  | .ok sig _ =>
    match F1.checkUnit f1Fuel sig with
    | .ok wf => .verified sig wf
    | .error why =>
      if why.startsWith "out of fuel" then .limit
      else .rejected why

end Recheck.F1Bridge
