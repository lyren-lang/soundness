import Recheck.Term

/-!
# Values

Terms compute to values: what `instance`, `apply`, `project`, `eliminate` and `induct`
in the kernel of Lyren give, written here as an evaluator with closures. Two values are
compared as `convertible` in `substitution.lyr` compares two normal forms.
-/

namespace Recheck

/-- A level as a value: the maximum of `const` and of each variable with its number.
A variable is named by the depth of its binder. -/
structure SLvl where
  const : Nat
  vars : List (Nat × Nat)
  deriving Repr, Inhabited

namespace SLvl

def ofConst (n : Nat) : SLvl := ⟨n, []⟩

def ofVar (u : Nat) : SLvl := ⟨0, [(u, 0)]⟩

def shift (l : SLvl) (n : Nat) : SLvl :=
  ⟨l.const + n, l.vars.map fun (u, k) => (u, k + n)⟩

def max (a b : SLvl) : SLvl := ⟨Nat.max a.const b.const, a.vars ++ b.vars⟩

/-- Whether `b` bounds `a` whatever the variables are, as `below` in `terms.lyr`. -/
def le (a b : SLvl) : Bool :=
  (a.const ≤ b.const || b.vars.any fun (_, k) => a.const ≤ k) &&
  a.vars.all fun (u, n) => b.vars.any fun (v, k) => u == v && n ≤ k

def eq (a b : SLvl) : Bool := le a b && le b a

end SLvl

/-! ## Dimensions

A dimension as a value is a join of cells in normal form: no cell holds another one, the
atoms of a cell and the cells are in order. Two dimensions are one if and only if these
lists are equal, since the algebra is free on the variables and their reversals. -/

abbrev Atom := Nat × Bool

abbrev Dim := List (List Atom)

namespace Dim

def atomLt (a b : Atom) : Bool := a.1 < b.1 || (a.1 == b.1 && !a.2 && b.2)

def insertAtom (a : Atom) : List Atom → List Atom
  | [] => [a]
  | b :: rest =>
    if a == b then b :: rest
    else if atomLt a b then a :: b :: rest
    else b :: insertAtom a rest

def cellLt : List Atom → List Atom → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if a == b then cellLt as bs else atomLt a b

def insertCell (c : List Atom) : Dim → Dim
  | [] => [c]
  | d :: rest =>
    if c == d then d :: rest
    else if cellLt c d then c :: d :: rest
    else d :: insertCell c rest

def norm (cells : Dim) : Dim :=
  let cells := cells.map fun c => c.foldl (fun acc a => insertAtom a acc) []
  let kept := cells.filter fun c => !(cells.any fun d => d != c && d.all (c.contains ·))
  kept.foldl (fun acc c => insertCell c acc) []

def zero : Dim := []

def one : Dim := [[]]

def var (k : Nat) : Dim := [[(k, true)]]

def join (a b : Dim) : Dim := norm (a ++ b)

def meet (a b : Dim) : Dim := norm (a.flatMap fun c => b.map fun d => c ++ d)

/-- The reversal, by the laws of De Morgan. -/
def neg (a : Dim) : Dim :=
  a.foldl (fun acc cell => meet acc (cell.map fun (v, s) => [(v, !s)])) one

/-- A face is a dimension without the cells that ask a variable to be 0 and 1, as
`consistent` in `faces.lyr`. As a dimension `i ∧ ¬i` is not 0, but it holds nowhere. -/
def face (a : Dim) : Dim :=
  a.filter fun cell => !(cell.any fun (v, s) => cell.contains (v, !s))

end Dim

/-- A step from an input of a constructor to a part of it. -/
inductive Step where
  | proj (i : Nat)
  /-- The part is the result of the function that the input is. -/
  | arg
  deriving Repr, Inhabited, BEq

/-- Which parts of an input of a constructor are elements of a sum of its group. The
declared type of the input says so, as `hypotheses` in `kernel_sums.lyr` reads it. -/
inductive Shape where
  | none
  | self (sum : Nat)
  | pair (l r : Shape)
  | fn (result : Shape)
  deriving Repr, Inhabited

/-- The parts that are of a sum, in the order of their hypotheses. -/
def Shape.leaves : Shape → List (List Step × Nat)
  | .none => []
  | .self sum => [([], sum)]
  | .pair l r =>
    (l.leaves.map fun (steps, sum) => (Step.proj 0 :: steps, sum)) ++
      (r.leaves.map fun (steps, sum) => (Step.proj 1 :: steps, sum))
  | .fn result => result.leaves.map fun (steps, sum) => (Step.arg :: steps, sum)

/-- `motive_for`: the first motive for a sum. -/
def motiveFor {α} (motives : List (α × Nat)) (sum : Nat) : Option α :=
  (motives.find? fun (_, s) => s == sum).map (·.1)

mutual

inductive Head where
  | var (level : Nat)
  | const (addr : Nat)
  /-- An induction over a number without a numeral at its end. -/
  | natrec (motive zero step number : Val)
  /-- A transport that stays. -/
  | tr (line : Clo) (face : Dim) (x : Val)
  /-- An element of any type from a proof of what cannot hold. It never computes, so a
  call, a component or a point of it stays too. -/
  | refuted (motive proof : Val)
  /-- A composition that stays. Each side has its face and its point at the dimension of
  the tube. -/
  | comp (a : Val) (sides : List (Dim × Clo)) (x : Val)

inductive Val where
  /-- A variable or a constant, and what waits for it, the last first. -/
  | neu (h : Head) (sp : List Frame)
  | lvl (l : SLvl)
  | univ (l : SLvl)
  | levelTy | u32 | bool | nat | usage | tt | ff
  | num (n : Nat) (isNat : Bool)
  | pi (schema : Bool) (dom : Val) (cod : Clo)
  | pirow (dom : Val) (cod : Clo) (row : List (Nat × Option Clo))
  | lam (dom : Val) (body : Clo)
  | sig (named : Bool) (dom : Val) (cod : Clo)
  | pair (a b ty : Val)
  /-- The carrier is a type, or a line of types (`plam`). -/
  | path (carrier a b : Val)
  | refl (a : Val)
  | plam (face : Dim) (body : Clo)
  | dim (r : Dim)
  /-- What a dimension has in the place of a type. It is none and converts to nothing. -/
  | dimTy
  /-- A number that is no numeral and no single factor: a sum of products of factors,
  each with the numeral that counts it. A product can stand more than once. -/
  | poly (terms : List (List Val × Nat))
  | order (x y : Val)
  | bound (order : Val) (given : Option Val)
  | joint (a b : Val)
  | scaled (a b : Val)

inductive Frame where
  | app (a : Val)
  | proj (i : Nat)
  | papp (left right : Val) (r : Dim)
  | pelim (motive method : Val)
  | cases (motive no yes : Val)
  | ind (motives : List (Val × Nat)) (methods : List Val)

inductive Clo where
  | mk (env : List Val) (body : Term)
  /-- The result of an induction at a part of a function: the function, its type, and
  the steps that lead on from its result. -/
  | res (motives : List (Val × Nat)) (methods : List Val) (value ty : Val)
      (steps : List Step)
  /-- The line of the domains, for a line of function or pair types. -/
  | domOf (line : Clo)
  /-- The part of a line from an end to `r`: at `j` it is the line at `r ∧ j` from 0, and
  at `r ∨ ¬j` from 1. -/
  | part (line : Clo) (r : Dim) (fromOne : Bool)
  /-- The line of what stands behind the input `x`, which moves from the given end. -/
  | behind (line : Clo) (face : Dim) (x : Val) (fromOne : Bool)
  /-- A function, moved: it takes its input back to the start of the line. -/
  | trFn (line : Clo) (face : Dim) (x : Val)
  /-- For an induction along `| i -> t`: the motive at each point `t`, with the path from
  the start to it. -/
  | motiveLine (motive : Val) (path : Clo) (face : Dim)
  | meetLine (path : Clo) (r : Dim)
  /-- The type of a constructor at the parameters that a line of its sum has. -/
  | ctorLine (line : Clo) (ctor : Val)
  | const (x : Val)
  /-- The point of a side, changed: at an input, a component of it, or its point as a
  path. -/
  | atInput (u : Clo) (y : Val)
  | component (u : Clo) (index : Nat)
  | spot (u : Clo) (j : Dim)
  /-- A line from `r` on: at `k` it is the line at `r ∨ k`. -/
  | joinLine (line : Clo) (r : Dim)
  /-- The point of a side, moved to the end of a line of types. -/
  | movedOn (u line : Clo) (face : Dim)
  /-- An end of the path types of a line, and their carriers at one place. -/
  | endOf (line : Clo) (right : Bool)
  | carrierLine (line : Clo) (j : Dim)
  | compFn (a : Val) (sides : List (Dim × Clo)) (x : Val)
  | compPath (a : Val) (sides : List (Dim × Clo)) (x : Val)
  | trPath (line : Clo) (face : Dim) (x : Val)
  /-- The types behind an input of a pair, over the places of its composition. -/
  | placesFixed (dom : Val) (cod : Clo) (sides : List (Dim × Clo)) (x : Val)
  | placesVarying (line : Clo) (sides : List (Dim × Clo)) (x : Val)

end

instance : Inhabited Val := ⟨.u32⟩

structure CtorInfo where
  sum : Nat
  params : Nat
  /-- One for each input behind the parameters. -/
  shapes : List Shape
  deriving Inhabited

/-- What a checked declaration leaves for the next ones. -/
inductive Global where
  | opaque (type : Val)
  /-- `group` has the constructors of all sums that need each other, in their order. -/
  | sum (type : Val) (params : Nat) (group : List Nat)
  | ctor (type : Val) (info : CtorInfo)

structure St where
  /-- For a dimension that stands for any, where only the form of a type is read. -/
  generic : Nat := 0
  fuel : Nat
  depth : Nat := 0
  dump : Dump
  globals : Std.HashMap Nat Global := {}
  /-- The declarations that this checker could not check, for want of a rule. -/
  unknown : List Nat := []

abbrev M := EStateM Fault St

def step : M Unit := do
  let s ← get
  match s.fuel with
  | 0 => throw .limit
  | n + 1 => set { s with fuel := n }

def liftDM {α} (x : DM α) : M α := fun s =>
  match x (s.fuel, s.depth) with
  | .ok a (fuel, _) => .ok a { s with fuel }
  | .error e (fuel, _) => .error e { s with fuel }

/-- One level deeper in a term, see `deepest`. -/
def nest {α} (x : M α) : M α := do
  let s ← get
  if s.depth ≥ deepest then throw .limit
  set { s with depth := s.depth + 1 }
  let a ← x
  modify fun s' => { s' with depth := s.depth }
  pure a

def fail {α} (what : String) : M α := throw (.invalid what)

def noRule {α} (what : String) : M α := throw (.unsupported what)

/-- A declaration that an earlier check has accepted. -/
def global (addr : Nat) : M Global := do
  let s ← get
  match s.globals[addr]? with
  | some g => pure g
  | none =>
    if s.unknown.contains addr then noRule "a use of a declaration that was not checked"
    else fail s!"the declaration at {addr} is used before it is checked"

/-! ## Numbers

A number is a sum of products of factors, as in `arithmetic.lyr`. A factor is a number
that is not known. -/

abbrev Poly := List (List Val × Nat)

def toPoly : Val → M Poly
  | .num 0 _ => pure []
  | .num n _ => pure [([], n)]
  | .poly p => pure p
  | .neu h sp => pure [([.neu h sp], 1)]
  | _ => fail "a value where a number belongs"

/-- The numeral of a sum is one, and it comes last. A product that counts once and
stands alone is itself. -/
def ofPoly (p : Poly) : Val :=
  let constant := (p.filter (·.1.isEmpty)).foldl (fun n t => n + t.2) 0
  let rest := p.filter fun t => !t.1.isEmpty && t.2 != 0
  match rest, constant with
  | [], n => .num n true
  | [([a], 1)], 0 => a
  | rest, 0 => .poly rest
  | rest, n => .poly (rest ++ [([], n)])

def vAdd (a b : Val) : M Val := do pure (ofPoly ((← toPoly a) ++ (← toPoly b)))

def vMul (a b : Val) : M Val := do
  let x ← toPoly a
  let y ← toPoly b
  pure (ofPoly (x.flatMap fun (f, n) => y.map fun (g, m) => (f ++ g, n * m)))

def fresh (k : Nat) (dom : Val) : Val :=
  match dom with
  | .levelTy => .lvl (.ofVar k)
  | .dimTy => .dim (.var k)
  | .order x y => .bound (.order x y) (some (.neu (.var k) []))
  | _ => .neu (.var k) []

/-- Fresh variable for conversion (identical to `fresh`). -/
def freshConv (k : Nat) (dom : Val) : Val := fresh k dom

def evalLvl (env : List Val) : Lvl → M SLvl
  | .const n => pure (.ofConst n)
  | .var i off =>
    match env[i]? with
    | some (.lvl l) => pure (l.shift off)
    | some _ => fail "a value where a level belongs"
    | none => fail "a level out of scope"
  | .max a b => do pure ((← evalLvl env a).max (← evalLvl env b))

def evalDim (env : List Val) (r : DimT) : M Dim := do
  let mut out := Dim.zero
  for cell in r do
    let mut meet := Dim.one
    for (i, positive) in cell do
      match env[i]? with
      | some (.dim d) => meet := meet.meet (if positive then d else d.neg)
      | some _ => fail "a value where a dimension belongs"
      | none => fail "a dimension out of scope"
    out := out.join meet
  pure out

def evalFace (env : List Val) (r : DimT) : M Dim := do pure (← evalDim env r).face

def asDim : Val → M Dim
  | .dim r => pure r
  | _ => fail "a value where a dimension belongs"

def genericDim : M Val := do
  let s ← get
  set { s with generic := s.generic + 1 }
  pure (.dim (.var (1000000000000 + s.generic)))

/-- The arguments of a constructor, the first one first, if nothing else waits for it. -/
def arguments : List Frame → Option (List Val)
  | [] => some []
  | .app a :: rest => (arguments rest).map (· ++ [a])
  | _ => none

mutual

partial def eval (env : List Val) (t : Term) : M Val := nest do
  step
  match t with
  | .var i =>
    match env[i]? with
    | some v => pure v
    | none => fail "a variable out of scope"
  | .lvl l => pure (.lvl (← evalLvl env l))
  | .univ l => pure (.univ (← evalLvl env l))
  | .levelTy => pure .levelTy
  | .u32 => pure .u32
  | .bool => pure .bool
  | .nat => pure .nat
  | .usage => pure .usage
  | .tt => pure .tt
  | .ff => pure .ff
  | .num n isNat => pure (.num n isNat)
  | .pi s d c => pure (.pi s (← eval env d) (.mk env c))
  | .pirow d c row =>
    pure (.pirow (← eval env d) (.mk env c) (row.map fun (e, held) => (e, held.map (Clo.mk env))))
  | .lam d b => pure (.lam (← eval env d) (.mk env b))
  | .app f a => do vApp (← eval env f) (← eval env a)
  | .sig n d c => pure (.sig n (← eval env d) (.mk env c))
  | .pair a b ty => pure (.pair (← eval env a) (← eval env b) (← eval env ty))
  | .proj p i => do vProj (← eval env p) i
  | .path c a b => pure (.path (← eval env c) (← eval env a) (← eval env b))
  | .refl a => pure (.refl (← eval env a))
  | .plam face body => do
    -- `subst_points`: a path is refl where its face holds.
    let f ← evalFace env face
    if f == Dim.one then pure (.refl (← eval (.dim .zero :: env) body))
    else pure (.plam f (.mk env body))
  | .tr line face x => do moved (.mk env line) (← evalFace env face) (← eval env x)
  | .comp a sides x => do
    -- `subst_sides`: a side is gone where its face is false.
    let mut kept : List (Dim × Clo) := []
    for (face, point) in sides do
      let f ← evalFace env face
      if f != Dim.zero then kept := kept ++ [(f, Clo.mk env point)]
    composed (← eval env a) kept (← eval env x)
  | .papp p l r dim => do
    vPoint (← eval env p) (← eval env l) (← eval env r) (← evalDim env dim)
  | .pelim m d p => do vPelim (← eval env m) (← eval env d) (← eval env p)
  | .const a => pure (.neu (.const a) [])
  | .cases m n y b => do vCases (← eval env m) (← eval env n) (← eval env y) (← eval env b)
  | .ind ms meths target =>
    let ms ← ms.mapM fun (m, sum) => do pure (← eval env m, sum)
    let meths ← meths.mapM (eval env)
    vInd ms meths (← eval env target)
  | .add a b => do vAdd (← eval env a) (← eval env b)
  | .mul a b => do vMul (← eval env a) (← eval env b)
  | .order x y => pure (.order (← eval env x) (← eval env y))
  | .bound o g => do
    let given ← match g with
      | some g => pure (some (← eval env g))
      | none => pure none
    pure (.bound (← eval env o) given)
  | .joint a b => pure (.joint (← eval env a) (← eval env b))
  | .scaled a b => pure (.scaled (← eval env a) (← eval env b))
  | .refuted m q => pure (.neu (.refuted (← eval env m) (← eval env q)) [])
  | .natrec m z st n => do vNatRec (← eval env m) (← eval env z) (← eval env st) (← eval env n)

partial def Clo.inst (c : Clo) (v : Val) : M Val :=
  match c with
  | .mk env body => eval (v :: env) body
  | .res motives methods value ty steps =>
    match ty with
    | .pi _ _ cod => do resultAt motives methods (← vApp value v) (← cod.inst v) steps
    | _ => fail "a part of an input that is no function"
  | .domOf line => do
    match (← line.inst v) with
    | .pi _ dom _ => pure dom
    | .sig _ dom _ => pure dom
    | _ => fail "a line of types that has no inputs"
  | .part line r fromOne => do
    let j ← asDim v
    line.inst (.dim (if fromOne then r.join j.neg else r.meet j))
  | .behind line face x fromOne => do
    let r ← asDim v
    let place ← onTheWay (.domOf line) face x r fromOne
    match (← line.inst v) with
    | .pi _ _ cod => cod.inst place
    | .sig _ _ cod => cod.inst place
    | _ => fail "a line of types that has no inputs"
  | .trFn line face x => do
    let start ← onTheWay (.domOf line) face v .zero true
    moved (.behind line face v true) face (← vApp x start)
  | .motiveLine motive path face => do
    let r ← asDim v
    let start := Val.plam (face.join r.neg).face (.meetLine path r)
    let start ← if (face.join r.neg).face == Dim.one then pure (Val.refl (← path.inst (.dim .zero)))
      else pure start
    vApp (← vApp motive (← path.inst v)) start
  | .meetLine path r => do path.inst (.dim (r.meet (← asDim v)))
  | .ctorLine line ctor => do
    match (← line.inst v) with
    | .neu (.const _) sp =>
      match arguments sp with
      | some args =>
        let mut ty := ctor
        for a in args do
          let .pi _ _ cod := ty | fail "a constructor with too few parameters"
          ty ← cod.inst a
        pure ty
      | none => fail "a line of types that is no sum"
    | _ => fail "a line of types that is no sum"

  | .const x => pure x
  | .atInput u y => do vApp (← u.inst v) y
  | .component u index => do vProj (← u.inst v) index
  | .spot u j => do atPlace (← u.inst v) j
  | .joinLine line r => do line.inst (.dim (r.join (← asDim v)))
  | .movedOn u line face => do
    let i ← asDim v
    moved (.joinLine line i) (face.join i).face (← u.inst v)
  | .endOf line right => do
    match (← line.inst v) with
    | .path _ l r => pure (if right then r else l)
    | _ => fail "a line of types that are no path types"
  | .carrierLine line j => do
    match (← line.inst v) with
    | .path carrier _ _ => carrierAt carrier (.dim j)
    | _ => fail "a line of types that are no path types"
  | .compFn a sides x => do
    match a with
    | .pi _ _ cod =>
      composed (← cod.inst v) (sides.map fun ((f, u) : Dim × Clo) => (f, Clo.atInput u v)) (← vApp x v)
    | _ => fail "a composition of functions in what is no function type"
  | .compPath a sides x => do
    -- `composed_path`: at the place `j` the ends of the path type are two more sides.
    match a with
    | .path carrier l r =>
      let j ← asDim v
      let ends : List (Dim × Clo) := [(j.neg.face, .const l), (j.face, .const r)]
      let all := (sides.map fun ((f, u) : Dim × Clo) => (f, Clo.spot u j)) ++ ends
      composed (← carrierAt carrier v) (all.filter (·.1 != Dim.zero)) (← atPlace x j)
    | _ => fail "a composition of paths in what is no path type"
  | .trPath line face x => do
    -- `moved_path`: the point at `j` moves, and the ends of the type at each point of
    -- the line are the sides of a composition. Where the face holds nothing moves.
    let j ← asDim v
    let point ← atPlace x j
    let ends : List (Dim × Clo) :=
      [(j.neg.face, .endOf line false), (j.face, .endOf line true)]
    let sides := if face == Dim.zero then ends else (face, Clo.const point) :: ends
    composedOver (.carrierLine line j) face (sides.filter (·.1 != Dim.zero)) point
  | .placesFixed dom cod sides x => do cod.inst (← filled dom sides x (← asDim v))
  | .placesVarying line sides x => do
    let r ← asDim v
    let value ← composedOver (.meetLine (.domOf line) r) Dim.zero (tubeUntil sides x r) x
    match (← line.inst v) with
    | .pi _ _ cod => cod.inst value
    | .sig _ _ cod => cod.inst value
    | _ => fail "a line of types that has no inputs"

/-- `at_place`: the point of a path that is refl or given by its points. -/
partial def atPlace (path : Val) (j : Dim) : M Val :=
  match path with
  | .plam _ body => body.inst (.dim j)
  | .refl a => pure a
  | _ => fail "a point of a path whose points are not known"

/-- `tube_until`: the sides up to `r`, and the base where `r` is 0. -/
partial def tubeUntil (sides : List (Dim × Clo)) (x : Val) (r : Dim) : List (Dim × Clo) :=
  ((sides.map fun ((f, u) : Dim × Clo) => (f, Clo.meetLine u r)) ++ [(r.neg.face, Clo.const x)]).filter
    (·.1 != Dim.zero)

/-- `filled`: the composition up to `r`, which is `x` at 0 and the whole one at 1. -/
partial def filled (a : Val) (sides : List (Dim × Clo)) (x : Val) (r : Dim) : M Val :=
  composed a (tubeUntil sides x r) x

/-- `composed_over`: the composition along a line of types. Move the base and each point
of a side to the end of the line, and compose there. -/
partial def composedOver (line : Clo) (face : Dim) (sides : List (Dim × Clo)) (x : Val) :
    M Val := do
  composed (← line.inst (.dim .one)) (sides.map fun ((f, u) : Dim × Clo) => (f, Clo.movedOn u line face))
    (← moved line face x)

/-- A level above all that are in use, with room for a comparison. -/
partial def above : M Nat := do
  let s ← get
  set { s with generic := s.generic + 1000000 }
  pure (1000000000000 + s.generic)

/-- `composed` in `composition.lyr`: a composition takes the base, which each side meets
at 0, to the point that the sides give at 1. It computes by the type, and on an unknown
type it stays. -/
partial def composed (a : Val) (sides : List (Dim × Clo)) (x : Val) : M Val := nest do
  step
  -- The first side that holds everywhere gives the result.
  if let some (_, u) := sides.find? (·.1 == Dim.one) then return (← u.inst (.dim .one))
  let stays : Val := .neu (.comp a sides x) []
  match a with
  | .univ _ => noRule "a glued type"
  | .pi false dom _ => pure (.lam dom (.compFn a sides x))
  | .sig named dom cod =>
    -- `composed_pair`: the second component moves over the places of the first one, if
    -- its type can name that.
    let first := sides.map fun ((f, u) : Dim × Clo) => (f, Clo.component u 0)
    let second := sides.map fun ((f, u) : Dim × Clo) => (f, Clo.component u 1)
    let start ← vProj x 0
    let head ← composed dom first start
    let rest ← if named then
        composedOver (.placesFixed dom cod first start) Dim.zero second (← vProj x 1)
      else composed (← cod.inst head) second (← vProj x 1)
    pure (.pair head rest a)
  | .order _ _ => pure x
  | .path _ _ _ =>
    -- A path moves only if it is refl or given by its points, and so each side.
    let known : Val → Bool
      | .plam _ _ | .refl _ => true
      | _ => false
    if !known x then return stays
    let i ← genericDim
    for (_, u) in sides do
      if !known (← u.inst i) then return stays
    -- `constant_face`: the result is constant where a side holds whose end is.
    let mut face := Dim.zero
    for (f, u) in sides do
      let still ← match (← u.inst (.dim .one)) with
        | .plam g _ => pure g
        | .refl _ => pure Dim.one
        | _ => fail "a side that is a path at one end alone"
      face := (face.join (f.meet still).face).face
    pure (.plam face (.compPath a sides x))
  | .u32 | .bool | .nat | .usage =>
    -- The result is `x` if each side is `x` all the way.
    let i ← genericDim
    let k ← above
    for (_, u) in sides do
      if !(← conv k (← u.inst i) x) then return stays
    pure x
  | .neu (.const s) sp =>
    match (← get).globals[s]?, arguments sp with
    | some (.sum _ params group), some args =>
      if args.length > params then return stays
      let built : Val → M Bool
        | .neu (.const c) _ => do
          match (← get).globals[c]? with
          | some (.ctor _ _) => pure true
          | _ => pure false
        | _ => pure false
      if (← built x) then
        let i ← genericDim
        let mut same := true
        for (_, u) in sides do
          match x, (← u.inst i) with
          | .neu (.const c) _, .neu (.const c') _ => if c != c' then same := false
          | _, _ => same := false
        if same then
          -- A constructor without inputs is itself.
          match x with
          | .neu (.const c) xsp =>
            match (← get).globals[c]?, arguments xsp with
            | some (.ctor _ info), some xargs =>
              if info.shapes.isEmpty && xargs.length == info.params then return x
              noRule "a composition of constructors with inputs"
            | _, _ => pure ()
          | _ => pure ()
      if sides.isEmpty && args.isEmpty then
        -- `enumeration`: each constructor of the sum is the sum itself, and it has one.
        let mut found := false
        for c in group do
          match (← get).globals[c]? with
          | some (.ctor _ info) =>
            if info.sum == s then
              if !info.shapes.isEmpty || info.params != 0 then return stays
              found := true
          | _ => return stays
        if found then return x
      pure stays
    | _, _ => pure stays
  | _ => pure stays

/-- `on_the_way`: the place at `r` of `x`, which moves along a line from the given end.
That is a transport over the part of the line from there to `r`, and it is constant
where `r` is that end. -/
partial def onTheWay (line : Clo) (face : Dim) (x : Val) (r : Dim) (fromOne : Bool) : M Val :=
  moved (.part line r fromOne) (face.join (if fromOne then r else r.neg)).face x

/-- `moved` in `transport.lyr`: a transport takes `x` from the start of a line of types
to its end. Where its face holds the result is `x`. It computes by the type of the line,
and on an unknown type it stays. -/
partial def moved (line : Clo) (face : Dim) (x : Val) : M Val := nest do
  step
  if face == Dim.one then return x
  let stays : Val := .neu (.tr line face x) []
  match (← line.inst (← genericDim)) with
  | .univ _ | .u32 | .bool | .nat | .usage => pure x
  | .pi false _ _ =>
    let .pi _ dom _ ← line.inst (.dim .one) | fail "a line of types that changes its form"
    pure (.lam dom (.trFn line face x))
  | .sig _ _ _ =>
    let start ← vProj x 0
    let head ← moved (.domOf line) face start
    let rest ← moved (.behind line face start false) face (← vProj x 1)
    pure (.pair head rest (← line.inst (.dim .one)))
  | .path _ _ _ =>
    match x with
    | .refl _ | .plam _ _ =>
      let still ← match x with
        | .plam g _ => pure g
        | _ => pure Dim.one
      pure (.plam (face.meet still).face (.trPath line face x))
    | _ => pure stays
  | .neu (.const s) sp =>
    match (← get).globals[s]?, arguments sp, x with
    | some (.sum _ params _), some args, .neu (.const c) xsp =>
      if args.isEmpty then return x
      if args.length > params then return stays
      match (← get).globals[c]?, arguments xsp with
      | some (.ctor cty info), some xargs =>
        if xargs.length != info.params + info.shapes.length then return stays
        -- `moved_element`: a constructor moves input by input, like a pair.
        let .neu _ endSp ← line.inst (.dim .one) | fail "a line of types that changes its form"
        let mut value : Val := .neu (.const c) endSp
        let mut types : Clo := .ctorLine line cty
        for input in xargs.drop info.params do
          value ← vApp value (← moved (.domOf types) face input)
          types := .behind types face input false
        pure value
      | _, _ => pure stays
    | some (.sum _ _ _), some args, _ => if args.isEmpty then pure x else pure stays
    | _, _, _ => pure stays
  | _ => pure stays

/-- The result of an induction at one part of an input, as `with_results`: a part of a
function `r` has the result `| z -> elim (r z)`. -/
partial def resultAt (motives : List (Val × Nat)) (methods : List Val) (value ty : Val) :
    List Step → M Val
  | [] => vInd motives methods value
  | .proj i :: rest =>
    match ty with
    | .sig _ dom cod => do
      if i = 0 then resultAt motives methods (← vProj value 0) dom rest
      else
        resultAt motives methods (← vProj value 1) (← cod.inst (← vProj value 0)) rest
    | _ => fail "a part of an input that is no pair"
  | .arg :: rest =>
    match ty with
    | .pi false dom _ => pure (.lam dom (.res motives methods value ty rest))
    | _ => fail "a part of an input that is no function"

partial def vApp (f a : Val) : M Val :=
  match f with
  | .lam _ body => body.inst a
  | .neu h sp => pure (.neu h (.app a :: sp))
  | _ => fail "an argument for what is no function"

partial def vProj (p : Val) (i : Nat) : M Val :=
  match p with
  | .pair a b _ => pure (if i = 0 then a else b)
  | .neu h sp => pure (.neu h (.proj i :: sp))
  | _ => fail "a projection of what is no pair"

/-- `recur` in `arithmetic.lyr`: an induction over a number computes from the numeral at
its end. `elim p z s 0` is `z`, and `elim p z s (n + 1)` is `s n (elim p z s n)`. -/
partial def vNatRec (motive zero stepFn number : Val) : M Val := do
  let p ← toPoly number
  let count := (p.filter (·.1.isEmpty)).foldl (fun n t => n + t.2) 0
  let rest := ofPoly (p.filter (!·.1.isEmpty))
  let start : Val := match rest with
    | .num 0 _ => zero
    | _ => .neu (.natrec motive zero stepFn rest) []
  let mut value := start
  let mut place := rest
  for _ in [0:count] do
    step
    value ← vApp (← vApp stepFn place) value
    place ← vAdd place (.num 1 true)
  pure value

/-- `point` in `substitution.lyr`: a path by its points computes, `refl` has one point,
and any other path gives one of its ends at an endpoint. -/
partial def vPoint (p left right : Val) (r : Dim) : M Val :=
  match p with
  | .plam _ body => body.inst (.dim r)
  | .refl a => pure a
  | .neu h sp =>
    if r == Dim.zero then pure left
    else if r == Dim.one then pure right
    else pure (.neu h (.papp left right r :: sp))
  | _ => fail "a point of what is no path"

/-- `eliminate` in `substitution.lyr`: an induction along `refl` is its method. -/
partial def vPelim (motive method proof : Val) : M Val :=
  match proof with
  | .refl _ => pure method
  -- `moved_method`: the method moves over the motive at each point of the path.
  | .plam face body => moved (.motiveLine motive body face) face method
  | .neu h sp => pure (.neu h (.pelim motive method :: sp))
  | _ => fail "a path induction along what is no path"

partial def vCases (motive no yes b : Val) : M Val :=
  match b with
  | .tt => pure yes
  | .ff => pure no
  | .neu h sp => pure (.neu h (.cases motive no yes :: sp))
  | _ => fail "an induction over what is no bool"

/-- `induct` in `kernel_sums.lyr`: at a constructor the induction is its method, at the
inputs of the constructor and at the results for those parts that are of a sum with a
motive. The methods follow the constructors of the group and leave out those of a sum
without a motive. -/
partial def vInd (motives : List (Val × Nat)) (methods : List Val) (target : Val) : M Val := nest do
  step
  match target with
  | .neu (.const c) sp =>
    match (← get).globals[c]?, arguments sp with
    | some (.ctor cty info), some args =>
      if args.length != info.params + info.shapes.length then
        return .neu (.const c) (.ind motives methods :: sp)
      if (motiveFor motives info.sum).isNone then fail "an induction over a sum without a motive"
      let some (.sum _ _ group) := (← get).globals[info.sum]?
        | fail "a constructor without its sum"
      let mut index := 0
      for g in group do
        if g == c then break
        match (← get).globals[g]? with
        | some (.ctor _ other) =>
          if (motiveFor motives other.sum).isSome then index := index + 1
        | _ => noRule "a use of a declaration that was not checked"
      let some method := methods[index]? | fail "an induction without a method"
      let mut ty := cty
      for p in args.take info.params do
        let .pi _ _ cod := ty | fail "a constructor with too few parameters"
        ty ← cod.inst p
      let mut fn := method
      for (value, shape) in (args.drop info.params).zip info.shapes do
        let .pi _ dom cod := ty | fail "a constructor with too few inputs"
        fn ← vApp fn value
        for (steps, sum) in shape.leaves do
          if (motiveFor motives sum).isSome then
            fn ← vApp fn (← resultAt motives methods value dom steps)
        ty ← cod.inst value
      pure fn
    | _, _ => pure (.neu (.const c) (.ind motives methods :: sp))
  | .neu h sp => pure (.neu h (.ind motives methods :: sp))
  | _ => fail "an induction over what is no element of a sum"

/-- The type of the points at `r` of a path over a carrier, as `carrier_at`. -/
partial def carrierAt (carrier r : Val) : M Val :=
  match carrier with
  | .plam _ body => body.inst r
  | _ => pure carrier


/-- Whether two values of one type are one, below `k` binders. A clause is a function
that gives the same at a fresh input, and a pair is what has the same components. -/
partial def conv (k : Nat) (x y : Val) : M Bool := nest do
  step
  match x, y with
  | .lvl a, .lvl b => pure (a.eq b)
  | .univ a, .univ b => pure (a.eq b)
  | .levelTy, .levelTy => pure true
  | .u32, .u32 => pure true
  | .bool, .bool => pure true
  | .nat, .nat => pure true
  | .usage, .usage => pure true
  | .tt, .tt => pure true
  | .ff, .ff => pure true
  | .num n _, .num m _ => pure (n == m)
  | .pi s d c, .pi s' d' c' =>
    if s != s' then return false
    if !(← conv k d d') then return false
    let v := freshConv k d
    conv (k + 1) (← c.inst v) (← c'.inst v)
  | .sig _ d c, .sig _ d' c' =>
    if !(← conv k d d') then return false
    let v := freshConv k d
    conv (k + 1) (← c.inst v) (← c'.inst v)
  | .pirow d c row, .pirow d' c' row' =>
    -- `same_codomain`: two rows are one if each entry of either has its like in the
    -- other one. Where each row has one failure, their types are compared once.
    if !(← conv k d d') then return false
    let v := freshConv k d
    if !(← conv (k + 1) (← c.inst v) (← c'.inst v)) then return false
    let failures := fun (r : List (Nat × Option Clo)) => (r.filter (·.2.isSome)).length
    let within := fun (r other : List (Nat × Option Clo)) (compared : Bool) => do
      for (e, held) in r do
        let mut found := false
        for (e', held') in other do
          if found || e != e' then continue
          match held', held with
          | none, _ => found := true
          | some _, none => found := compared
          | some h', some h =>
            found := compared || (← conv (k + 1) (← h'.inst v) (← h.inst v))
        if !found then return false
      pure true
    if !(← within row row' false) then return false
    within row' row (failures row + failures row' == 2)
  | .lam d b, .lam d' b' =>
    if !(← conv k d d') then return false
    let v := freshConv k d
    conv (k + 1) (← b.inst v) (← b'.inst v)
  | .lam d b, f =>
    let v := freshConv k d
    conv (k + 1) (← b.inst v) (← vApp f v)
  | f, .lam d b =>
    let v := freshConv k d
    conv (k + 1) (← vApp f v) (← b.inst v)
  | .pair a b ty, .pair a' b' ty' =>
    if !(← conv k ty ty') || !(← conv k a a') then return false
    match ty with
    | .sig _ _ cod =>
      match (← cod.inst a) with
      | .order x y =>
        match b, b' with
        | .bound o _, .bound o' _ => conv k o o'
        | .bound o _, _ => conv k o (.order x y)
        | _, .bound o' _ => conv k o' (.order x y)
        | _, _ => pure true
      | _ => conv k b b'
    | _ => conv k b b'
  | .pair a b ty, .neu h sp =>
    if !(← conv k a (← vProj (.neu h sp) 0)) then return false
    match ty with
    | .sig _ _ cod =>
      match (← cod.inst a) with
      | .order x y =>
        match b with
        | .bound o _ => conv k o (.order x y)
        | _ => pure true
      | _ => conv k b (← vProj (.neu h sp) 1)
    | _ => conv k b (← vProj (.neu h sp) 1)
  | .neu h sp, .pair a b ty =>
    if !(← conv k (← vProj (.neu h sp) 0) a) then return false
    match ty with
    | .sig _ _ cod =>
      match (← cod.inst a) with
      | .order x y =>
        match b with
        | .bound o _ => conv k o (.order x y)
        | _ => pure true
      | _ => conv k (← vProj (.neu h sp) 1) b
    | _ => conv k (← vProj (.neu h sp) 1) b
  | .path c a b, .path c' a' b' =>
    -- Two carriers are one if they agree at a fresh dimension. So a line of types that
    -- does not vary is the type itself (`same_carrier`).
    let i := Val.dim (.var k)
    pure ((← conv (k + 1) (← carrierAt c i) (← carrierAt c' i)) && (← conv k a a')
      && (← conv k b b'))
  | .refl a, .refl a' => conv k a a'
  -- Two clauses are one if their points at a fresh dimension are. No other path is a
  -- clause: paths have no eta.
  | .plam f b, .plam f' b' =>
    if f != f' then return false
    let i := Val.dim (.var k)
    conv (k + 1) (← b.inst i) (← b'.inst i)
  | .neu h sp, .neu h' sp' =>
    if !(← convHead k h h') then return false
    convSpine k sp sp'
  | .poly p, other => do polyCompare k p (← toPoly other) true
  | other, .poly p => do
    match other with
    | .neu _ _ | .num _ _ => polyCompare k (← toPoly other) p true
    | _ => pure false
  | .order x y, .order x' y' => pure ((← conv k x x') && (← conv k y y'))
  -- Two proofs of one order are one proof. A proof and the proof that it holds are one.
  | .bound o _, .bound o' _ => conv k o o'
  | .joint a b, .joint a' b' => pure ((← conv k a a') && (← conv k b b'))
  | .scaled a b, .scaled a' b' => pure ((← conv k a a') && (← conv k b b'))
  | .bound _ (some g), other => conv k g other
  | other, .bound _ (some g) => conv k g other
  | _, _ => pure false

partial def convHead (k : Nat) : Head → Head → M Bool
  | .var a, .var b => pure (a == b)
  | .const a, .const b => pure (a == b)
  | .natrec m z s n, .natrec m' z' s' n' => do
    -- Matching polynomial factors can bring together recursors with different
    -- motives. Only compare their branches when the motives agree, since eta
    -- expansion could otherwise apply a number as a function.
    if !(← conv k m m') then return false
    if !(← conv k z z') then return false
    if !(← conv k s s') then return false
    conv k n n'
  -- `same_transport`: the same face, a line that has the same types and an equal `x`.
  -- Two refutations are one if they give the same type, as in `convertible`.
  | .refuted m _, .refuted m' _ => conv k m m'
  | .tr line face x, .tr line' face' x' => do
    if face != face' then return false
    let i := Val.dim (.var k)
    return (← conv (k + 1) (← line.inst i) (← line'.inst i)) && (← conv k x x')
  -- `same_composition`: the types, the bases and the sides, in their order and on the
  -- same faces.
  | .comp a sides x, .comp a' sides' x' => do
    if !(← conv k a a') || !(← conv k x x') || sides.length != sides'.length then return false
    let i := Val.dim (.var k)
    for ((f, u), (f', u')) in sides.zip sides' do
      if f != f' then return false
      if !(← conv (k + 1) (← u.inst i) (← u'.inst i)) then return false
    pure true
  | _, _ => pure false

/-- Two products are one if each factor of the one has one of its own in the other. -/
partial def sameProduct (k : Nat) : List Val → List Val → M Bool
  | [], [] => pure true
  | [], _ => pure false
  | a :: rest, other => do
    let mut seen : List Val := []
    let mut left := other
    while true do
      match left with
      | [] => return false
      | b :: tail =>
        if (← conv k a b) then return (← sameProduct k rest (seen.reverse ++ tail))
        seen := b :: seen
        left := tail
    pure false

/-- Each product once, with all that counts it. -/
partial def gather (k : Nat) (p : Poly) : M Poly := do
  let mut out : Poly := []
  for (f, n) in p do
    let mut found := false
    let mut next : Poly := []
    for (g, m) in out do
      if !found && (← sameProduct k f g) then
        found := true
        next := next ++ [(g, m + n)]
      else next := next ++ [(g, m)]
    out := if found then next else out ++ [(f, n)]
  pure (out.filter (·.2 != 0))

/-- `same_number` and `at_most`: each product of `x` counts in `y` as often, or at least
as often. -/
partial def polyCompare (k : Nat) (x y : Poly) (exact : Bool) : M Bool := do
  let x ← gather k x
  let y ← gather k y
  if exact && x.length != y.length then return false
  for (f, n) in x do
    let mut count := 0
    for (g, m) in y do
      if (← sameProduct k f g) then count := m
    if exact then
      if n != count then return false
    else if n > count then return false
  pure true

partial def convSpine (k : Nat) : List Frame → List Frame → M Bool
  | [], [] => pure true
  | f :: rest, f' :: rest' => do
    if !(← convSpine k rest rest') then return false
    match f, f' with
    | .app a, .app a' => conv k a a'
    | .proj i, .proj i' => pure (i == i')
    | .papp l r dim, .papp l' r' dim' =>
      pure (dim == dim' && (← conv k l l') && (← conv k r r'))
    | .pelim m d, .pelim m' d' => pure ((← conv k m m') && (← conv k d d'))
    | .cases m n y, .cases m' n' y' =>
      pure ((← conv k m m') && (← conv k n n') && (← conv k y y'))
    | .ind ms meths, .ind ms' meths' =>
      if ms.length != ms'.length || meths.length != meths'.length then return false
      for ((m, sum), (m', sum')) in ms.zip ms' do
        if sum != sum' then return false
        if !(← conv k m m') then return false
      for (m, m') in meths.zip meths' do
        if !(← conv k m m') then return false
      pure true
    | _, _ => pure false
  | _, _ => pure false

end

def quoteDim (k : Nat) (r : Dim) : M DimT :=
  r.mapM fun cell => cell.mapM fun (u, s) =>
    if u < k then pure (k - 1 - u, s) else fail "a dimension out of scope"

def quoteLvl (k : Nat) (l : SLvl) : M Lvl := do
  let mut out : Lvl := .const l.const
  for (u, off) in l.vars do
    if u ≥ k then fail "a level out of scope"
    out := .max out (.var (k - 1 - u) off)
  pure out

mutual

/-- The term of a value below `k` binders. -/
partial def quote (k : Nat) (v : Val) : M Term := nest do
  step
  match v with
  | .neu h sp =>
    let head ← match h with
      | .var u => if u < k then pure (Term.var (k - 1 - u)) else fail "a variable out of scope"
      | .const a => pure (Term.const a)
      | .natrec m z st n =>
        pure (Term.natrec (← quote k m) (← quote k z) (← quote k st) (← quote k n))
      | .refuted m q => pure (Term.refuted (← quote k m) (← quote k q))
      | .tr line face x =>
        pure (Term.tr (← quote (k + 1) (← line.inst (.dim (.var k)))) (← quoteDim k face)
          (← quote k x))
      | .comp a sides x =>
        let sides ← sides.mapM fun (f, u) => do
          pure (← quoteDim k f, ← quote (k + 1) (← u.inst (.dim (.var k))))
        pure (Term.comp (← quote k a) sides (← quote k x))
    quoteSpine k head sp
  | .poly p =>
    let mut out : Term := .num 0 true
    for (factors, n) in p.reverse do
      let mut product : Term := .num n true
      for f in factors.reverse do
        product := .mul (← quote k f) product
      out := .add product out
    pure out
  | .order x y => pure (.order (← quote k x) (← quote k y))
  | .bound o g =>
    let given ← match g with
      | some g => pure (some (← quote k g))
      | none => pure none
    pure (.bound (← quote k o) given)
  | .joint a b => pure (.joint (← quote k a) (← quote k b))
  | .scaled a b => pure (.scaled (← quote k a) (← quote k b))
  | .lvl l => pure (.lvl (← quoteLvl k l))
  | .univ l => pure (.univ (← quoteLvl k l))
  | .levelTy => pure .levelTy
  | .u32 => pure .u32
  | .bool => pure .bool
  | .nat => pure .nat
  | .usage => pure .usage
  | .tt => pure .tt
  | .ff => pure .ff
  | .num n isNat => pure (.num n isNat)
  | .pi s d c => pure (.pi s (← quote k d) (← quote (k + 1) (← c.inst (fresh k d))))
  | .pirow d c row =>
    let v := fresh k d
    let row ← row.mapM fun (e, held) => do
      match held with
      | some h => pure (e, some (← quote (k + 1) (← h.inst v)))
      | none => pure (e, none)
    pure (.pirow (← quote k d) (← quote (k + 1) (← c.inst v)) row)
  | .lam d b => pure (.lam (← quote k d) (← quote (k + 1) (← b.inst (fresh k d))))
  | .sig n d c => pure (.sig n (← quote k d) (← quote (k + 1) (← c.inst (fresh k d))))
  | .pair a b ty => pure (.pair (← quote k a) (← quote k b) (← quote k ty))
  | .path c a b => pure (.path (← quote k c) (← quote k a) (← quote k b))
  | .refl a => pure (.refl (← quote k a))
  | .plam face body =>
    pure (.plam (← quoteDim k face) (← quote (k + 1) (← body.inst (.dim (.var k)))))
  | .dim _ => fail "a dimension where a value belongs"
  | .dimTy => fail "a dimension where a value belongs"

partial def quoteSpine (k : Nat) (head : Term) : List Frame → M Term
  | [] => pure head
  | frame :: rest => do
    let inner ← quoteSpine k head rest
    match frame with
    | .app a => pure (.app inner (← quote k a))
    | .proj i => pure (.proj inner i)
    | .papp l r dim => pure (.papp inner (← quote k l) (← quote k r) (← quoteDim k dim))
    | .pelim m d => pure (.pelim (← quote k m) (← quote k d) inner)
    | .cases m n y => pure (.cases (← quote k m) (← quote k n) (← quote k y) inner)
    | .ind ms meths =>
      let ms ← ms.mapM fun (m, sum) => do pure (← quote k m, sum)
      pure (.ind ms (← meths.mapM (quote k)) inner)

end

end Recheck
