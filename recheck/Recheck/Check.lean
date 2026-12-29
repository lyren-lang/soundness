import Recheck.Value

/-!
# The rules

The type of a term, as `derive_step` in `kernel.lyr` and the files beside it give it, and
the checks of a declared sum, as `verify_sum` in `kernel_sums.lyr`.

Not checked here, because the theory forgets them: usages, braces and the labels of pair
types. The kernel compares all three.
-/

namespace Recheck

/-- The inputs in scope: a variable for each, and its type. -/
structure Ctx where
  env : List Val := []
  types : List Val := []
  size : Nat := 0

def Ctx.bind (ctx : Ctx) (dom : Val) : Ctx × Val :=
  let v := fresh ctx.size dom
  ({ env := v :: ctx.env, types := dom :: ctx.types, size := ctx.size + 1 }, v)

/-- Each variable of a level is an input that is a level, as `verify_rank`. -/
def checkLvl (ctx : Ctx) : Lvl → M Unit
  | .const _ => pure ()
  | .var i _ =>
    match ctx.types[i]? with
    | some .levelTy => pure ()
    | some _ => fail "a value where a level belongs"
    | none => fail "a level out of scope"
  | .max a b => do checkLvl ctx a; checkLvl ctx b

def sortOf (ty : Val) : M SLvl :=
  match ty with
  | .univ l => pure l
  | _ => fail "a type is expected, and this is in no universe"

def isLevelTy : Term → Bool
  | .levelTy => true
  | _ => false

/-- A function type at arguments. -/
def instAll (ty : Val) : List Val → M Val
  | [] => pure ty
  | a :: rest =>
    match ty with
    | .pi _ _ cod => do instAll (← cod.inst a) rest
    | _ => fail "an argument for what is no function type"

def applyAll (f : Val) : List Val → M Val
  | [] => pure f
  | a :: rest => do applyAll (← vApp f a) rest

/-- `goal_of`: what a motive gives for an element of type `t a i`, which is `p i x`. -/
def goalOf (motive : Val) (params : Nat) (ty element : Val) : M Val := do
  let .neu (.const _) sp := ty | fail "an element of what is no sum"
  let some args := arguments sp | fail "an element of what is no sum"
  vApp (← applyAll motive (args.drop params)) element

/-- Each dimension of a face or of a point is an input that is a dimension, as
`verify_cells`. -/
def checkCells (ctx : Ctx) (r : DimT) : M Unit := do
  for cell in r do
    for (i, _) in cell do
      match ctx.types[i]? with
      | some .dimTy => pure ()
      | _ => fail "a value where a dimension belongs"

/-- `endpoints`: the inputs in scope, with the endpoints of a cell in place of its
dimensions. -/
def onCell (env : List Val) (cell : List (Nat × Bool)) : List Val :=
  env.zipIdx.map fun (v, i) =>
    match cell.find? (·.1 == i) with
    | some (_, positive) => .dim (if positive then Dim.one else Dim.zero)
    | none => v

/-- `verify_constant`: on each cell of a face, `| i -> t` has the point `t` at 0
everywhere. -/
def checkConstant (ctx : Ctx) (body : Term) (face : DimT) : M Unit := do
  for cell in face do
    let env := onCell ctx.env cell
    let point ← eval (.dim (.var ctx.size) :: env) body
    let start ← eval (.dim .zero :: env) body
    if !(← conv (ctx.size + 1) point start) then
      fail "a line that is not constant where its face holds"

/-- `scope_on`: the inputs in scope on a cell, each with its type there. -/
def ctxOnCell (ctx : Ctx) (cell : List (Nat × Bool)) : M Ctx := do
  let env := onCell ctx.env cell
  let types ← ctx.types.mapM fun ty => do
    match ty with
    | .levelTy | .dimTy => pure ty
    | _ => eval env (← quote ctx.size ty)
  pure { env, types, size := ctx.size }

mutual

partial def infer (ctx : Ctx) (t : Term) : M Val := nest do
  step
  match t with
  | .var i =>
    match ctx.types[i]? with
    | some .levelTy => fail "a level where a value belongs"
    | some .dimTy => fail "a dimension where a value belongs"
    | some ty => pure ty
    | none => fail "a variable out of scope"
  | .lvl _ => fail "a level where a value belongs"
  | .univ l =>
    checkLvl ctx l
    pure (.univ ((← evalLvl ctx.env l).shift 1))
  | .levelTy => fail "the type of levels is in no universe"
  | .u32 | .bool | .nat | .usage => pure (.univ (.ofConst 0))
  | .tt | .ff => pure .bool
  | .num n isNat =>
    if isNat then pure .nat
    else if n < 4294967296 then pure .u32
    else fail "a numeral that is no u32 without the mark of a nat"
  | .pi true _ _ => fail "a function of levels is in no universe"
  | .pi false d c => binderSort ctx d c
  | .sig _ d c => binderSort ctx d c
  | .pirow d c row =>
    -- `derive_codomain`: the type is in the largest universe of its input, its result
    -- and the types that its failures carry. A failure has the number 14, and the other
    -- effects come before it and carry nothing.
    let left ← sortOf (← infer ctx d)
    let (inner, _) := ctx.bind (← eval ctx.env d)
    let mut rank ← sortOf (← infer inner c)
    if row.isEmpty then fail "a result with an empty row"
    for (effect, held) in row do
      match held with
      | some h =>
        if effect != 14 then fail "an effect that carries a type and is no failure"
        rank := rank.max (← sortOf (← infer inner h))
      | none =>
        if effect == 0 || effect > 13 then fail "an entry of a row that is no effect"
    pure (.univ (left.max rank))
  | .lam d b =>
    if isLevelTy d then fail "a function of levels needs its type"
    let _ ← sortOf (← infer ctx d)
    let dv ← eval ctx.env d
    let (inner, _) := ctx.bind dv
    let bodyTy ← infer inner b
    pure (.pi false dv (.mk ctx.env (← quote inner.size bodyTy)))
  | .app f a =>
    if let .lam _ _ := f then fail "a call that is not computed"
    match (← infer ctx f) with
    | .pi true _ cod =>
      match a with
      | .lvl l =>
        checkLvl ctx l
        cod.inst (.lvl (← evalLvl ctx.env l))
      | _ => fail "a value where a level belongs"
    | .pi false dom cod =>
      check ctx a dom
      cod.inst (← eval ctx.env a)
    | _ => fail "an argument for what is no function"
  | .pair a b ty =>
    let _ ← sortOf (← infer ctx ty)
    match (← eval ctx.env ty) with
    | .sig named dom cod =>
      check ctx a dom
      check ctx b (← cod.inst (← eval ctx.env a))
      pure (.sig named dom cod)
    | _ => fail "a pair whose type is no pair type"
  | .proj p i =>
    match (← infer ctx p) with
    | .sig _ dom cod =>
      if i = 0 then pure dom
      else cod.inst (← vProj (← eval ctx.env p) 0)
    | _ => fail "a projection of what is no pair"
  | .path c a b =>
    -- A path type is in the universe of its carrier. Over a line of types, the ends are
    -- in the types at 0 and at 1 (`derive_path`).
    let l ← match c with
      | .plam [] body => sortOf (← infer (ctx.bind .dimTy).1 body)
      | .plam _ _ => fail "a line of types with a face"
      | _ => sortOf (← infer ctx c)
    let cv ← eval ctx.env c
    check ctx a (← carrierAt cv (.dim .zero))
    check ctx b (← carrierAt cv (.dim .one))
    pure (.univ l)
  | .refl a =>
    let ty ← infer ctx a
    let av ← eval ctx.env a
    pure (.path ty av av)
  | .plam face body =>
    -- `derive_points`: a path by its points runs over the line of the types that they
    -- have, from the point at 0 to the point at 1. Where its face holds it is refl, so
    -- there the line of types and the points are constant.
    let (inner, _) := ctx.bind .dimTy
    let ty ← infer inner body
    let tyTerm ← quote inner.size ty
    checkCells ctx face
    checkConstant ctx tyTerm face
    checkConstant ctx body face
    let line := Val.plam Dim.zero (.mk ctx.env tyTerm)
    pure (.path line (← eval (.dim .zero :: ctx.env) body) (← eval (.dim .one :: ctx.env) body))
  | .tr line face x =>
    -- `derive_transport`: where the face holds the result is `x`, so there the line is
    -- one type.
    let _ ← sortOf (← infer (ctx.bind .dimTy).1 line)
    checkCells ctx face
    checkConstant ctx line face
    check ctx x (← eval (.dim .zero :: ctx.env) line)
    eval (.dim .one :: ctx.env) line
  | .comp a sides x =>
    -- `derive_composition`: each side gives a point of `a` for every `i` where its face
    -- holds. It meets `x` at 0, and two sides that hold together give one point. A side
    -- is a term only on the cells of its face, and so is the scope there.
    let _ ← sortOf (← infer ctx a)
    let av ← eval ctx.env a
    check ctx x av
    for ((face, point), index) in sides.zipIdx do
      checkCells ctx face
      for cell in face do
        let on ← ctxOnCell ctx cell
        let (inner, _) := on.bind .dimTy
        check inner point (← eval on.env a)
        if !(← conv ctx.size (← eval (.dim .zero :: on.env) point) (← eval on.env x)) then
          fail "a side of a composition that does not start at its base"
      for (other, point') in sides.drop (index + 1) do
        -- `verify_overlaps`, on the cells that both faces have.
        let both := face.flatMap fun c => other.map fun c' => c ++ c'
        for cell in both do
          if cell.any fun (v, s) => cell.contains (v, !s) then continue
          let env := Val.dim (.var ctx.size) :: onCell ctx.env cell
          if !(← conv (ctx.size + 1) (← eval env point) (← eval env point')) then
            fail "two sides of a composition that differ where both hold"
    pure av
  | .papp p left right r =>
    -- `derive_point`: the point of a path that does not compute, at a dimension that
    -- is no endpoint. It keeps both ends, which must be those of the type of the path.
    match p with
    | .plam _ _ | .refl _ => fail "a point that is not computed"
    | _ => pure ()
    let .path carrier x y ← infer ctx p
      | fail "a point of what is no path"
    checkCells ctx r
    if r.isEmpty || r.any (·.isEmpty) then fail "a point at an endpoint that is not computed"
    let rv ← evalDim ctx.env r
    check ctx left (← carrierAt carrier (.dim .zero))
    check ctx right (← carrierAt carrier (.dim .one))
    if !(← conv ctx.size x (← eval ctx.env left)) || !(← conv ctx.size y (← eval ctx.env right)) then
      fail "a point keeps other ends than its path has"
    carrierAt carrier (.dim rv)
  | .pelim motive method proof =>
    let .path line start stop ← infer ctx proof
      | fail "a path induction along what is no path"
    -- `in_one_type`: a line of types that does not vary is the type that it has
    -- everywhere. An induction runs along paths in one type.
    let carrier ← carrierAt line (.dim .zero)
    if !(← conv (ctx.size + 1) (← carrierAt line (.dim (.var ctx.size))) carrier) then
      fail "a path induction along a path over a line of types"
    let .pi false a rest ← infer ctx motive
      | fail "the motive of a path induction is no function"
    if !(← conv ctx.size a carrier) then
      fail "the motive of a path induction takes another end"
    let z := fresh ctx.size a
    let .pi false p last ← rest.inst z
      | fail "the motive of a path induction takes no path"
    if !(← conv (ctx.size + 1) p (.path carrier start z)) then
      fail "the motive of a path induction takes another path"
    let .univ _ ← last.inst (fresh (ctx.size + 1) p)
      | fail "the motive of a path induction leads to no universe"
    let mv ← eval ctx.env motive
    check ctx method (← vApp (← vApp mv start) (.refl start))
    vApp (← vApp mv stop) (← eval ctx.env proof)
  | .const addr =>
    match (← global addr) with
    | .opaque ty => pure ty
    | .sum ty _ _ => pure ty
    | .ctor ty _ => pure ty
  | .cases motive no yes b =>
    let .pi false dom cod ← infer ctx motive
      | fail "the motive of an induction over bool is no function"
    if !(← conv ctx.size dom .bool) then fail "the motive of an induction takes no bool"
    let .univ _ ← cod.inst (fresh ctx.size dom)
      | fail "the motive of an induction over bool leads to no universe"
    let mv ← eval ctx.env motive
    check ctx no (← vApp mv .ff)
    check ctx yes (← vApp mv .tt)
    check ctx b .bool
    vApp mv (← eval ctx.env b)
  | .ind motives methods target => inferInd ctx motives methods target
  | .add a b | .mul a b =>
    check ctx a .nat
    check ctx b .nat
    pure .nat
  | .order x y =>
    check ctx x .nat
    check ctx y .nat
    pure (.univ (.ofConst 0))
  | .bound order given =>
    -- `derive_bound`: `x <= y` follows from `p <= q` if `y + p` has all that `x + q` has.
    let _ ← infer ctx order
    let .order x y ← eval ctx.env order | fail "a proof that states no order"
    let (p, q) ← match given with
      | some g => proves ctx g
      | none => pure (Val.num 0 true, Val.num 0 true)
    if !(← polyCompare ctx.size (← toPoly (← vAdd x q)) (← toPoly (← vAdd y p)) false) then
      fail "an order that does not follow by counting"
    pure (.order x y)
  | .joint a b =>
    let (x, y) ← proves ctx a
    let (z, w) ← proves ctx b
    pure (.order (← vAdd x z) (← vAdd y w))
  | .scaled a b =>
    -- `derive_scaled`: a number can stand for one of the two proofs, as `0 <= n`.
    let left ← infer ctx a
    let right ← infer ctx b
    let ((x, y), (z, w)) ← match left, right with
      | .nat, .order z w => pure ((Val.num 0 true, ← eval ctx.env a), (z, w))
      | .order x y, .nat => pure ((x, y), (Val.num 0 true, ← eval ctx.env b))
      | .order x y, .order z w => pure ((x, y), (z, w))
      | _, _ => fail "a product of what proves no order"
    -- `x <= y` and `z <= w` give `x * w + y * z <= x * z + y * w`.
    pure (.order (← vAdd (← vMul x w) (← vMul y z)) (← vAdd (← vMul x z) (← vMul y w)))
  | .refuted motive proof =>
    let (x, y) ← proves ctx proof
    let .pi false dom cod ← infer ctx motive
      | fail "the motive of a refutation is no function"
    if !(← conv ctx.size dom (.order x y)) then fail "the motive of a refutation takes another order"
    let .univ _ ← cod.inst (fresh ctx.size dom)
      | fail "the motive of a refutation leads to no universe"
    -- `x <= y` is false if `x` has all that `y + 1` has.
    if !(← polyCompare ctx.size (← toPoly (← vAdd y (.num 1 true))) (← toPoly x) false) then
      fail "a refutation of an order that can hold"
    vApp (← eval ctx.env motive) (← eval ctx.env proof)
  | .natrec motive zero stepFn number =>
    let .pi false dom cod ← infer ctx motive
      | fail "the motive of an induction over a number is no function"
    if !(← conv ctx.size dom .nat) then fail "the motive of an induction takes no number"
    let .univ _ ← cod.inst (fresh ctx.size dom)
      | fail "the motive of an induction over a number leads to no universe"
    let mv ← eval ctx.env motive
    check ctx zero (← vApp mv (.num 0 true))
    -- The step takes `n` and `p n` to `p (n + 1)`.
    let .pi false sdom scod ← infer ctx stepFn
      | fail "the step of an induction takes no number"
    if !(← conv ctx.size sdom .nat) then fail "the step of an induction takes no number"
    let n := fresh ctx.size .nat
    let .pi false hdom hcod ← scod.inst n
      | fail "the step of an induction takes no hypothesis"
    if !(← conv (ctx.size + 1) hdom (← vApp mv n)) then
      fail "the step of an induction takes another hypothesis"
    let after ← hcod.inst (fresh (ctx.size + 1) hdom)
    if !(← conv (ctx.size + 2) after (← vApp mv (← vAdd n (.num 1 true)))) then
      fail "the step of an induction gives another type"
    check ctx number .nat
    vApp mv (← eval ctx.env number)

/-- `derive_proof`: the order that a term proves. -/
partial def proves (ctx : Ctx) (t : Term) : M (Val × Val) := do
  match (← infer ctx t) with
  | .order x y => pure (x, y)
  | _ => fail "a term that proves no order"

/-- A function type and a pair type are in the larger universe of their two parts. -/
partial def binderSort (ctx : Ctx) (d c : Term) : M Val := do
  if isLevelTy d then fail "a level input that is not in front"
  let left ← sortOf (← infer ctx d)
  let (inner, _) := ctx.bind (← eval ctx.env d)
  let right ← sortOf (← infer inner c)
  pure (.univ (left.max right))

partial def check (ctx : Ctx) (t : Term) (ty : Val) : M Unit := nest do
  step
  match t, ty with
  | .lam .levelTy b, .pi true _ cod =>
    let (inner, v) := ctx.bind .levelTy
    check inner b (← cod.inst v)
  | .lam d b, .pi false dom cod =>
    if isLevelTy d then fail "a level input where a value is expected"
    let _ ← sortOf (← infer ctx d)
    if !(← conv ctx.size (← eval ctx.env d) dom) then
      fail "the input of a clause has another type than its function type says"
    let (inner, v) := ctx.bind dom
    check inner b (← cod.inst v)
  | _, _ =>
    let actual ← infer ctx t
    if !(← conv ctx.size actual ty) then fail "a term has another type than is expected"

/-- `derive_induction` in `kernel_sums.lyr`. The target is in `t a i`. Each motive is for
a sum `s` of the group of `t` and takes the indices of `s a` and an element to a universe.
There is one method for each constructor of a sum with a motive, in the order of the
group. The term is in `p i x`. -/
partial def inferInd (ctx : Ctx) (motives : List (Term × Nat)) (methods : List Term)
    (target : Term) : M Val := do
  let tty ← infer ctx target
  let .neu (.const s) sp := tty
    | fail "an induction over what is no element of a sum"
  let .sum _ nparams group ← global s
    | fail "an induction over what is no element of a sum"
  let some args := arguments sp
    | fail "an induction over what is no element of a sum"
  if args.length < nparams then fail "a sum at too few parameters"
  let params := args.take nparams
  if (motiveFor motives s).isNone then fail "an induction without a motive for its sum"
  let mut mvs : List (Val × Nat) := []
  for (motive, ms) in motives do
    let .sum family _ other ← global ms
      | fail "a motive for what is no sum"
    if other != group then fail "a motive for a sum of another group"
    checkMotive ctx.size (← infer ctx motive) (← instAll family params)
      (.neu (.const ms) (params.reverse.map .app))
    mvs := mvs ++ [(← eval ctx.env motive, ms)]
  let mut rest := methods
  for c in group do
    let .ctor cty info ← global c
      | fail "a method for what is no constructor"
    if (motiveFor mvs info.sum).isNone then continue
    let method :: tail := rest
      | fail "an induction with fewer methods than its sums have constructors"
    checkMethod ctx mvs params method c cty info
    rest := tail
  if !rest.isEmpty then fail "an induction with more methods than its sums have constructors"
  let some own := motiveFor mvs s | fail "an induction without a motive for its sum"
  goalOf own nparams tty (← eval ctx.env target)

/-- `motive_wanted`: the type of a motive for `s a` takes its indices, then an element,
to a universe. -/
partial def checkMotive (k : Nat) (mty family element : Val) : M Unit := do
  match family with
  | .pi false dom cod =>
    let .pi false mdom mcod := mty
      | fail "a motive takes too few indices"
    if !(← conv k mdom dom) then fail "a motive takes an index of another type"
    let v := fresh k dom
    checkMotive (k + 1) (← mcod.inst v) (← cod.inst v) (← vApp element v)
  | _ =>
    let .pi false mdom mcod := mty
      | fail "the motive of an induction is no function"
    if !(← conv k mdom element) then fail "the motive of an induction takes another sum"
    let .univ _ ← mcod.inst (fresh k mdom)
      | fail "the motive of an induction leads to no universe"

/-- `method_type`: the method for a constructor `c` takes its inputs, behind each one a
hypothesis for every part of it that is of a sum with a motive, and gives the motive at
the constructor. -/
partial def checkMethod (ctx : Ctx) (mvs : List (Val × Nat)) (params : List Val)
    (method : Term) (c : Nat) (cty : Val) (info : CtorInfo) : M Unit := do
  let mut ty ← instAll cty params
  let mut mt ← infer ctx method
  let mut k := ctx.size
  let mut value : Val := .neu (.const c) (params.reverse.map .app)
  for shape in info.shapes do
    let .pi false dom cod := ty
      | fail "a constructor with too few inputs"
    let .pi false mdom mcod := mt
      | fail "a method takes too few inputs"
    if !(← conv k mdom dom) then fail "a method takes an input of another type"
    let y := fresh k dom
    k := k + 1
    mt ← mcod.inst y
    for (steps, sum) in shape.leaves do
      let some q := motiveFor mvs sum | continue
      let .pi false hdom hcod := mt
        | fail "a method takes too few hypotheses"
      checkHypothesis k q info.params hdom dom y steps
      mt ← hcod.inst (fresh k hdom)
      k := k + 1
    ty ← cod.inst y
    value ← vApp value y
  let some own := motiveFor mvs info.sum | fail "a method for a sum without a motive"
  if !(← conv k mt (← goalOf own info.params ty value)) then fail "a method gives another type"

/-- `hypotheses`: the hypothesis for a part `r` of a type `s a j` is `q j r`. For a part
that is the result of a function it is `forall (z : e) -> q j (r z)`. -/
partial def checkHypothesis (k : Nat) (q : Val) (params : Nat) (claim ty value : Val) :
    List Step → M Unit
  | [] => do
    if !(← conv k claim (← goalOf q params ty value)) then
      fail "a method takes a hypothesis of another type"
  | .proj i :: rest =>
    match ty with
    | .sig _ dom cod => do
      if i = 0 then checkHypothesis k q params claim dom (← vProj value 0) rest
      else
        checkHypothesis k q params claim (← cod.inst (← vProj value 0)) (← vProj value 1) rest
    | _ => fail "a part of an input that is no pair"
  | .arg :: rest =>
    match ty, claim with
    | .pi false dom cod, .pi false cdom ccod => do
      if !(← conv k cdom dom) then fail "a method takes a hypothesis of another type"
      let z := fresh k dom
      checkHypothesis (k + 1) q params (← ccod.inst z) (← cod.inst z) (← vApp value z) rest
    | _, _ => fail "a method takes a hypothesis of another type"

end

/-- A signature is a type, or a function of levels that leads to one, as
`verify_signature`. -/
partial def checkSignature (ctx : Ctx) (t : Term) : M Unit := do
  match t with
  | .pi true d c =>
    if !isLevelTy d then fail "a function of levels with another input"
    let (inner, _) := ctx.bind .levelTy
    checkSignature inner c
  | _ => let _ ← sortOf (← infer ctx t)

/-- `verify_typed`: a value has the type that its declaration states. -/
def verifyTyped (value claim : Term) : M Unit := do
  match claim, value with
  | .u32, .num n false =>
    if n < 4294967296 then pure () else fail "a numeral that is no u32"
  | .bool, .tt => pure ()
  | .bool, .ff => pure ()
  | _, _ =>
    checkSignature {} claim
    check {} value (← eval [] claim)

/-! ## Declared sums -/

def headArgs : Term → Term × List Term
  | .app f a => let (h, args) := headArgs f; (h, args ++ [a])
  | t => (t, [])

/-- Whether a term mentions the sum at `oldest` or a younger one, as `occurrence`. An
opaque definition counts, since nothing here looks into it. -/
partial def occurs (oldest : Nat) (t : Term) : M Bool := nest do
  step
  match t with
  | .const a =>
    let r ← liftDM ((← get).dump.record a)
    match r.tag with
    | 49 => pure (a ≥ oldest)
    | 50 => pure (r.x ≥ oldest)
    | _ => pure true
  | .var _ | .lvl _ | .univ _ | .levelTy | .u32 | .bool | .nat | .usage | .tt | .ff
  | .num _ _ => pure false
  | .pi _ d c | .sig _ d c | .lam d c | .app d c | .add d c | .mul d c | .order d c | .joint d c
  | .scaled d c | .refuted d c =>
    pure ((← occurs oldest d) || (← occurs oldest c))
  | .bound o g =>
    match g with
    | some g => pure ((← occurs oldest o) || (← occurs oldest g))
    | none => occurs oldest o
  | .natrec m z st n =>
    pure ((← occurs oldest m) || (← occurs oldest z) || (← occurs oldest st) || (← occurs oldest n))
  | .pair a b c | .path a b c | .pelim a b c | .papp a b c _ =>
    pure ((← occurs oldest a) || (← occurs oldest b) || (← occurs oldest c))
  | .proj p _ => occurs oldest p
  | .refl a => occurs oldest a
  | .plam _ a => occurs oldest a
  | .tr line _ x => pure ((← occurs oldest line) || (← occurs oldest x))
  | .pirow d c row =>
    if (← occurs oldest d) || (← occurs oldest c) then return true
    for (_, held) in row do
      if let some h := held then
        if (← occurs oldest h) then return true
    pure false
  | .comp a sides x =>
    if (← occurs oldest a) || (← occurs oldest x) then return true
    for (_, u) in sides do
      if (← occurs oldest u) then return true
    pure false
  | .cases m n y b =>
    pure ((← occurs oldest m) || (← occurs oldest n) || (← occurs oldest y) || (← occurs oldest b))
  | .ind ms meths target =>
    if (← occurs oldest target) then return true
    for (m, sum) in ms do
      if sum ≥ oldest || (← occurs oldest m) then return true
    for m in meths do
      if (← occurs oldest m) then return true
    pure false

/-- `beyond_indices`: whether the arguments of a sum are its own `n` parameters, `d`
binders below them, and then indices that do not mention the group. -/
def ownAt (oldest n : Nat) (args : List Term) (d : Nat) : M Bool := do
  if args.length < n then return false
  for (arg, j) in (args.take n).zipIdx do
    match arg with
    | .var i => if i != d + n - 1 - j then return false
    | .lvl (.var i 0) => if i != d + n - 1 - j then return false
    | _ => return false
  for arg in args.drop n do
    if (← occurs oldest arg) then return false
  pure true

/-- Strict positivity for the type of one input, as `misplaced`: a sum of the group at
the parameters of the declaration can be the whole input, a component of a pair or the
result of a function. -/
partial def misplaced (oldest : Nat) (members : List Nat) (n : Nat) (t : Term) (d : Nat) :
    M Shape := do
  let (head, args) := headArgs t
  if let .const a := head then
    if members.contains a then
      if (← ownAt oldest n args d) then return .self a
      else fail "an input of a constructor has a sum of its group at other parameters"
  match t with
  | .sig _ a b =>
    match (← misplaced oldest members n a d), (← misplaced oldest members n b (d + 1)) with
    | .none, .none => pure .none
    | l, r => pure (.pair l r)
  | .pi false a b =>
    if (← occurs oldest a) then fail "a constructor takes a function that takes its sum"
    match (← misplaced oldest members n b (d + 1)) with
    | .none => pure .none
    | result => pure (.fn result)
  | _ =>
    if (← occurs oldest t) then fail "a constructor mentions its sum where it may not"
    pure .none

/-- The inputs of a constructor behind the parameters, as `ordinary`. -/
partial def inputShapes (own oldest : Nat) (members : List Nat) (n : Nat) (t : Term)
    (d : Nat) : M (List Shape) := do
  match t with
  | .pi false dom cod =>
    pure ((← misplaced oldest members n dom d) ::
      (← inputShapes own oldest members n cod (d + 1)))
  | .pi true _ _ => fail "a constructor with a level behind its parameters"
  | .path _ _ _ => noRule "a sum with paths"
  | _ =>
    let (head, args) := headArgs t
    match head with
    | .const a =>
      if a == own && (← ownAt oldest n args d) then pure []
      else fail "a constructor that gives no element of its sum"
    | _ => fail "a constructor that gives no element of its sum"

partial def constructorsFrom (addr : Nat) : M (List Rec) := nest do
  step
  -- As `verify_constructors`: 1 and 2 name no record either, and end the list.
  if addr < 3 then return []
  let r ← liftDM ((← get).dump.record addr)
  if r.tag != 50 then fail s!"the record at {addr} with tag {r.tag} is no constructor"
  pure (r :: (← constructorsFrom r.z))

/-- `verify_family` and `family_rank`: a family takes its `n` parameters, then indices,
and leads to a universe. An index is in that universe or a smaller one. -/
partial def familyRank (ctx : Ctx) (family : Term) (n : Nat) : M SLvl := do
  match n, family with
  | n + 1, .pi _ d c => familyRank (ctx.bind (← eval ctx.env d)).1 c n
  | _ + 1, _ => fail "a sum with fewer inputs than parameters"
  | 0, .pi false d c =>
    let held ← sortOf (← infer ctx d)
    let rank ← familyRank (ctx.bind (← eval ctx.env d)).1 c 0
    if !(held.le rank) then fail "an index of a sum is in a larger universe than the sum"
    pure rank
  | 0, .univ l => evalLvl ctx.env l
  | 0, _ => fail "the type of a sum leads to no universe"

/-- The parameters of a constructor are those of its sum, as `verify_opened`. -/
def openOwn (ctx : Ctx) (family : Val) (ty : Term) : Nat → M (Ctx × Term)
  | 0 => pure (ctx, ty)
  | n + 1 =>
    match family, ty with
    | .pi s dom cod, .pi s' d rest => do
      if s != s' then fail "a constructor with another kind of parameter than its sum"
      if s then
        if !isLevelTy d then fail "a constructor with another kind of parameter than its sum"
      else
        let _ ← sortOf (← infer ctx d)
        if !(← conv ctx.size dom (← eval ctx.env d)) then
          fail "a constructor with another parameter than its sum"
      let (inner, v) := ctx.bind dom
      openOwn inner (← cod.inst v) rest n
    | _, _ => fail "a constructor with fewer inputs than its sum has parameters"

/-- The sums that share the list of constructors of `r`, which is its group. -/
def membersOf (d : Dump) (r : Rec) : List Rec :=
  d.recs.toList.filter fun m => m.tag == 49 && m.y == r.y

/-- The first part of `verify_sum`, for all sums of a group at its first one: the type
of each is closed, leads to a universe and mentions neither the group nor a younger sum.
No sum is before the one of the first constructor, and all have as many parameters. -/
def verifyFamilies (r : Rec) (ctors : List Rec) : M Unit := do
  let d := (← get).dump
  let some first := ctors.head? | fail "a sum without a list of constructors"
  let members := membersOf d r
  for c in ctors do
    if !(members.any (·.addr == c.x)) then fail "a constructor of a sum outside of its group"
  let head ← liftDM (d.record first.x)
  let mut found : List (Nat × Val) := []
  for m in members do
    if m.addr < first.x then fail "a sum before the oldest one of its group"
    if m.marks != head.marks then fail "sums of a group with other numbers of parameters"
    let family ← liftDM (d.termAt [] m.x)
    checkSignature {} family
    let _ ← familyRank {} family m.marks
    if (← occurs first.x family) then fail "the type of a sum mentions its group or a younger sum"
    found := found ++ [(m.addr, ← eval [] family)]
  for (addr, family) in found do
    modify fun s =>
      { s with globals := s.globals.insert addr (.sum family head.marks (ctors.map (·.addr))) }

/-- `verify_sum`. Each constructor of the sum takes the parameters, then inputs in which
the group stands strictly positive and which are in the universe of the sum, and gives
the sum at indices that do not mention the group. -/
def verifySum (r : Rec) : M Unit := do
  let d := (← get).dump
  if r.y < 3 then fail "a sum without a list of constructors"
  let ctors ← constructorsFrom r.y
  if !(← get).globals.contains r.addr then verifyFamilies r ctors
  let .sum famVal n _ ← global r.addr | fail "a sum that is none"
  let some first := ctors.head? | fail "a sum without a list of constructors"
  let members := (membersOf d r).map (·.addr)
  let family ← liftDM (d.termAt [] r.x)
  let rank ← familyRank {} family n
  for c in ctors do
    if c.x != r.addr then continue
    let cty ← liftDM (d.termAt [] c.y)
    let (ctx, inputs) ← openOwn {} famVal cty n
    let held ← sortOf (← infer ctx inputs)
    if !(held.le rank) then fail "an input of a constructor is in a larger universe than its sum"
    let shapes ← inputShapes r.addr first.x members n inputs 0
    let info : CtorInfo := { sum := r.addr, params := n, shapes }
    let ctyVal ← eval [] cty
    modify fun s => { s with globals := s.globals.insert c.addr (.ctor ctyVal info) }

/-! ## A unit -/

inductive Outcome where
  | ok
  | unsupported (why : String)
  | rejected (why : String)
  | limit
  deriving Repr, Inhabited

/-- What became of one declaration. `name` is the record that spells it, or zero. -/
structure Line where
  kind : String
  name : Nat
  outcome : Outcome
  /-- The record of what the declaration states, or zero. -/
  claim : Nat := 0

def attempt (x : M Unit) : M Outcome := fun s =>
  match x s with
  | .ok _ s' => .ok .ok s'
  | .error (.unsupported w) s' => .ok (.unsupported w) s'
  | .error (.invalid w) s' => .ok (.rejected w) s'
  | .error .limit s' => .ok .limit s'

/-- Forget a declaration that did not check, so that a use of it is no error of its own. -/
def forget (addrs : List Nat) : M Unit :=
  modify fun s =>
    { s with
      globals := addrs.foldl (fun g a => g.erase a) s.globals
      unknown := addrs ++ s.unknown }

/-- `verify_typed` at two records. A numeral with a mark is no `u32`, whatever the mark
names. -/
def verifyAt (value claim : Nat) : M Unit := do
  let d := (← get).dump
  let v ← liftDM (d.record value)
  let c ← liftDM (d.record claim)
  if c.tag == 5 && v.tag == 2 && v.y != 0 then fail "a numeral with a mark is no u32"
  verifyTyped (← liftDM (d.termAt [] value)) (← liftDM (d.termAt [] claim))

/-- `verify_split`: two clauses take the same first `n` inputs, and then one takes a
`u32` where the other takes a `bool`. Nothing else can tell them apart. -/
partial def checkSplit (k : Nat) (x y : Val) : Nat → M Unit
  | 0 =>
    match x, y with
    | .pi false .u32 _, .pi false .bool _ => pure ()
    | .pi false .bool _, .pi false .u32 _ => pure ()
    | _, _ => fail "two clauses that no input tells apart"
  | n + 1 =>
    match x, y with
    | .pi s dom cod, .pi s' dom' cod' => do
      if s != s' || !(← conv k dom dom') then fail "two clauses with other common inputs"
      let v := fresh k dom
      checkSplit (k + 1) (← cod.inst v) (← cod'.inst v) n
    | _, _ => fail "two clauses with too few inputs"

def checkEntry (r : Rec) : M Unit := do
  let d := (← get).dump
  let entry ← liftDM (d.record r.y)
  if entry.tag != 19 then fail "a declaration without a value and a type"
  let claim ← liftDM (d.record entry.y)
  match claim.tag with
  | 4 => let _ ← liftDM (d.lvlAt [] entry.x)
  | 29 =>
    -- `verify_entry`: two entries (28), their signatures (29) and the number of the
    -- inputs that they share.
    let arms ← liftDM (d.record entry.x)
    if arms.tag != 28 then fail "two signatures without two clauses"
    for (arm, sig) in [(arms.x, claim.x), (arms.y, claim.y)] do
      let e ← liftDM (d.record arm)
      if e.tag != 19 || e.y != sig then fail "a clause without its signature"
      verifyAt e.x sig
    checkSplit 0 (← eval [] (← liftDM (d.termAt [] claim.x)))
      (← eval [] (← liftDM (d.termAt [] claim.y))) claim.z
  | _ => verifyAt entry.x entry.y

def checkSeal (r : Rec) : M Unit := do
  let d := (← get).dump
  if r.x = 0 then fail "an assumption: an opaque definition without a body"
  verifyAt r.x r.y
  let ty ← eval [] (← liftDM (d.termAt [] r.y))
  modify fun s => { s with globals := s.globals.insert r.addr (.opaque ty) }

/-- The constructors that a sum lists, as far as they can be read. -/
def listed (d : Dump) (addr : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    match d.index[addr]? with
    | some r => if r.tag = 50 then addr :: listed d r.z fuel else []
    | none => []

structure Report where
  lines : Array Line
  /-- The calls (32) that the kernel replays and this checker does not. -/
  calls : Nat

/-- `check_fields` in `arena.lyr`, as `prepare_evidence` calls it: the fields of a record
that can name others name a record, nothing (0), or the end of a chain (1 and 2). The
kernel asks this of each record, also of one that no declaration reaches. It does not
look at bindings, at keys and names, at the lists of the reader, and at a demand. -/
def looseField (d : Dump) (r : Rec) : Option Nat :=
  let fields : List Nat :=
    if r.obligation != 0 then [r.x, r.y, r.z]
    else match r.tag with
      | 25 | 93 | 9 | 14 | 21 | 26 | 52 | 60 | 62 | 98 => []
      | 1 => if r.y == 0 || r.x > 0 then [] else [r.x, r.y, r.z]
      | 19 => if r.marks != 0 then [] else [r.x, r.y, r.z]
      | 2 => [r.y]
      | 3 | 15 | 48 => [r.x]
      | 10 | 29 => [r.x, r.y]
      | _ => [r.x, r.y, r.z]
  fields.find? fun field => !(field < 3 || d.index.contains field)

/-- Go through the records in their order, which is the order of the kernel's chain. A
record has an obligation if and only if its tag is one of the four that have one, as
`prepare_evidence` asks. -/
def checkUnit (d : Dump) (fuel : Nat) : Report := Id.run do
  let mut s : St := { fuel, dump := d }
  let mut lines : Array Line := #[]
  let mut calls := 0
  for r in d.recs do
    if let some field := looseField d r then
      let why := s!"a field of the record at {r.addr} names no record: {field}"
      return { lines := #[{ kind := "record", name := 0, outcome := Outcome.rejected why }],
               calls := 0 }
  for r in d.recs do
    let obliged := r.tag == 31 || r.tag == 32 || r.tag == 49 || r.tag == 67
    if obliged != (r.obligation != 0) || (obliged && r.obligation != r.tag) then
      lines := lines.push { kind := "record", name := 0, outcome := .rejected s!"the record at {r.addr} has a wrong obligation" }
      continue
    let (kind, name, work, owned) ← match r.tag with
      | 31 => pure ("definition", r.x, checkEntry r, ([] : List Nat))
      | 67 => pure ("opaque", r.z, checkSeal r, [r.addr])
      | 49 => pure ("sum", r.z, verifySum r,
          (membersOf d r).map (·.addr) ++ listed d r.y d.recs.size)
      | 32 => do calls := calls + 1; continue
      | _ => continue
    match attempt work s with
    | .ok outcome s' =>
      s := s'
      match outcome with
      | .ok => pure ()
      | _ =>
        match (forget owned) s with
        | .ok _ s' => s := s'
        | .error _ s' => s := s'
      let claim := match r.tag with
        | 31 => (d.index[r.y]?.map (·.y)).getD 0
        | 67 => r.y
        | _ => r.x
      lines := lines.push { kind, name, outcome, claim }
    | .error _ s' =>
      s := s'
      lines := lines.push { kind := kind, name := name, outcome := .limit }
    -- A check that stops in the middle of a term leaves its depth behind.
    s := { s with depth := 0 }
  pure { lines, calls }

end Recheck
