import Recheck.Records

/-!
# Terms

The terms of the part of Lyren's theory that this checker knows, with variables as
indices, and the function that makes them out of records. A record that it does not know
is `unsupported`: the checker then says nothing about its unit. A record that no rule of
the kernel could accept is `invalid`.

The theory forgets what only makes the kernel reject more: usages, braces, the labels of
pair types. So do these terms.
-/

namespace Recheck

/-- Why a check stops. -/
inductive Fault where
  /-- The checker does not know this part of the theory yet. -/
  | unsupported (what : String)
  /-- No rule gives this. -/
  | invalid (what : String)
  /-- The work that one unit may take is used up. -/
  | limit
  deriving Repr, Inhabited

/-- A level: the maximum of constants and of variables with a number added. -/
inductive Lvl where
  | const (n : Nat)
  | var (i : Nat) (off : Nat)
  | max (a b : Lvl)
  deriving Repr, Inhabited

/-- A dimension in the free De Morgan algebra: a join of cells, each a meet of atoms.
An atom is a variable, or its reversal if the mark is false. No cell is 0, and a cell
without atoms is 1. -/
abbrev DimT := List (List (Nat × Bool))

inductive Term where
  | var (i : Nat)
  /-- A level where a function of levels takes its argument. -/
  | lvl (l : Lvl)
  | univ (l : Lvl)
  /-- The type of levels. It is the domain of a level input and nothing else. -/
  | levelTy
  | u32 | bool | nat | usage
  | tt | ff
  | num (n : Nat) (isNat : Bool)
  /-- A function type. `schema` marks an input that is a level. -/
  | pi (schema : Bool) (dom cod : Term)
  /-- A function type whose result ends in a row of effects. An entry is the number of
  its effect and, for a failure, the type that it carries. No term has such a type but a
  variable, a component or a transport, since no clause can call for effects. -/
  | pirow (dom cod : Term) (row : List (Nat × Option Term))
  | lam (dom body : Term)
  | app (f a : Term)
  /-- A pair type. With a label, the type of the second component can name the first. -/
  | sig (named : Bool) (dom cod : Term)
  | pair (a b ty : Term)
  | proj (p : Term) (i : Nat)
  /-- `a = b` in one type. -/
  | path (carrier a b : Term)
  | refl (a : Term)
  /-- `| i -> t`: a path by its points, and a line of types where a carrier belongs. On
  its face the path is known to be constant. No program writes a face. -/
  | plam (face : DimT) (body : Term)
  /-- A transport of `x` along a line of types, which is one type on the face. -/
  | tr (line : Term) (face : DimT) (x : Term)
  /-- A composition in the type `a`: the base `x`, and sides that give a point of `a` on
  a face for each dimension of the tube. -/
  | comp (a : Term) (sides : List (DimT × Term)) (x : Term)
  /-- The point `p r` of a path that does not compute, with both ends of the path. -/
  | papp (p left right : Term) (r : DimT)
  /-- Path induction. -/
  | pelim (motive method proof : Term)
  /-- An opaque definition, a sum or a constructor, by the address of its record. -/
  | const (addr : Nat)
  /-- Induction over `bool`. -/
  | cases (motive no yes b : Term)
  /-- Induction over sums: a motive for each sum that it runs over, and the methods. -/
  | ind (motives : List (Term × Nat)) (methods : List Term) (target : Term)
  /-- The sum and the product of two numbers. -/
  | add (a b : Term)
  | mul (a b : Term)
  /-- The order `x <= y` of two numbers, a type. -/
  | order (x y : Term)
  /-- A proof that states its order, which follows by counting from the order that
  another proof has, or from `0 <= 0`. -/
  | bound (order : Term) (given : Option Term)
  /-- The sum and the product of two proofs of orders. -/
  | joint (a b : Term)
  | scaled (a b : Term)
  /-- From the proof of an order that cannot hold, whatever the motive says. -/
  | refuted (motive proof : Term)
  /-- Induction over a number. -/
  | natrec (motive zero step number : Term)

instance : Inhabited Term := ⟨.u32⟩

/-- The state of the reader: the steps that are left, and how deep it stands in a term. -/
abbrev DM := EStateM Fault (Nat × Nat)

/-- No walk goes deeper into a term than this, as the kernel of Lyren stops (E39) where
its calls nest too far. A list of records can be made to turn in a circle. -/
def deepest : Nat := 2000

def tick : DM Unit := do
  match (← get) with
  | (0, _) => throw .limit
  | (n + 1, depth) => set (n, depth)

def deeper {α} (x : DM α) : DM α := do
  let (fuel, depth) ← get
  if depth ≥ deepest then throw .limit
  set (fuel, depth + 1)
  let a ← x
  modify fun (fuel, _) => (fuel, depth)
  pure a

def unsupported {α} (what : String) : DM α := throw (.unsupported what)

def invalid {α} (what : String) : DM α := throw (.invalid what)

def Dump.record (d : Dump) (addr : Nat) : DM Rec :=
  match d.index[addr]? with
  | some r => pure r
  | none => invalid s!"{addr} names no record"

/-- A numeral below 10^9 stands for itself. A larger one is 10^9 and the address of a
record with the lowest nine digits and the rest, as `split_nat` in `syntax.lyr` reads. -/
partial def Dump.natAt (d : Dump) (n : Nat) : DM Nat := deeper do
  tick
  if n < 1000000000 then pure n
  else
    let cell ← d.record (n - 1000000000)
    let high ← d.natAt cell.y
    pure (cell.x % 1000000000 + 1000000000 * high)

private def indexOf (scope : List Nat) (key : Nat) : Option Nat :=
  go scope 0
where
  go : List Nat → Nat → Option Nat
    | [], _ => none
    | k :: rest, i => if k = key then some i else go rest (i + 1)

/-- The key of a binder is a record of its own (1) that spells no name and that no
binder around it has, as `extend_scope` in `kernel.lyr` asks. -/
def Dump.bind (d : Dump) (scope : List Nat) (key : Nat) : DM (List Nat) := do
  let r ← d.record key
  if r.tag != 1 || r.x != 0 then invalid s!"the key {key} of a binder is no key"
  if scope.contains key then invalid s!"the key {key} is bound twice"
  pure (key :: scope)

partial def Dump.lvlAt (d : Dump) (scope : List Nat) (addr : Nat) : DM Lvl := deeper do
  tick
  let r ← d.record addr
  match r.tag with
  | 15 =>
    let off ← d.natAt r.y
    if r.x = 0 then pure (.const off)
    else match indexOf scope r.x with
      | some i => pure (.var i off)
      | none => invalid s!"the level at {addr} names no input"
  | 16 => pure (.max (← d.lvlAt scope r.x) (← d.lvlAt scope r.y))
  | tag => invalid s!"the record at {addr} with tag {tag} is no level"

/-- The atoms (54) of a cell: a key, whether it stands as it is (1) or reversed (0), and
the next atom. -/
partial def Dump.atomsAt (d : Dump) (scope : List Nat) (addr : Nat) :
    DM (List (Nat × Bool)) := deeper do
  tick
  if addr = 0 then return []
  let r ← d.record addr
  if r.tag != 54 || r.y > 1 then invalid s!"the record at {addr} is no atom of a dimension"
  match indexOf scope r.x with
  | some i => pure ((i, r.y == 1) :: (← d.atomsAt scope r.z))
  | none => invalid s!"the dimension at {addr} names no input"

/-- The cells (55) of a dimension: the atoms and the next cell. -/
partial def Dump.dimAt (d : Dump) (scope : List Nat) (addr : Nat) : DM DimT := deeper do
  tick
  if addr = 0 then return []
  let r ← d.record addr
  if r.tag != 55 then invalid s!"the record at {addr} with tag {r.tag} is no dimension"
  pure ((← d.atomsAt scope r.x) :: (← d.dimAt scope r.y))

mutual

partial def Dump.termAt (d : Dump) (scope : List Nat) (addr : Nat) : DM Term := deeper do
  tick
  let r ← d.record addr
  match r.tag with
  | 1 =>
    match indexOf scope addr with
    | some i => pure (.var i)
    | none => invalid s!"the variable at {addr} is not in scope"
  | 2 =>
    let n ← d.natAt r.x
    -- As `derive_step`: a numeral whose mark is a record of `nat` is one, and each other
    -- numeral is a `u32`. A mark of 1 or 2 names no record.
    if r.y < 3 then pure (.num n false)
    else pure (.num n ((← d.record r.y).tag = 34))
  | 3 => pure (.univ (← d.lvlAt scope r.x))
  | 4 => pure .levelTy
  | 5 => pure .u32
  | 6 => pure .bool
  | 7 => pure .tt
  | 8 => pure .ff
  | 34 => pure .nat
  | 35 => pure .usage
  | 10 =>
    let f ← d.termAt scope r.x
    let arg ← d.record r.y
    if arg.tag = 15 || arg.tag = 16 then pure (.app f (.lvl (← d.lvlAt scope r.y)))
    else pure (.app f (← d.termAt scope r.y))
  | 11 =>
    let result ← d.record r.z
    if result.tag != 94 then d.binderAt scope r (.pi false)
    else
      let dom ← d.termAt scope r.y
      let inner ← d.bind scope r.x
      if result.y = 0 then invalid s!"the result at {r.z} has no row"
      pure (.pirow dom (← d.termAt inner result.x) (← d.rowAt inner result.y))
  | 17 => d.binderAt scope r (.pi true)
  | 12 => d.binderAt scope r .lam
  | 46 => d.binderAt scope r (.sig ((← d.record r.x).z != 0))
  | 36 =>
    if r.z = 0 then
      if r.x = 0 then pure (.refl (← d.termAt scope r.y))
      else invalid s!"the path type at {addr} has no end"
    else
      pure (.path (← d.termAt scope r.x) (← d.termAt scope r.y) (← d.termAt scope r.z))
  | 39 => pure (.pelim (← d.termAt scope r.x) (← d.termAt scope r.y) (← d.termAt scope r.z))
  | 47 => pure (.pair (← d.termAt scope r.x) (← d.termAt scope r.y) (← d.termAt scope r.z))
  | 48 =>
    if r.y > 1 then invalid s!"the projection at {addr} has the number {r.y}"
    pure (.proj (← d.termAt scope r.x) r.y)
  | 49 => pure (.const addr)
  | 50 => pure (.const addr)
  | 67 => pure (.const addr)
  | 79 =>
    let link ← d.record r.y
    if link.tag != 53 || link.z != 0 then invalid s!"the induction at {addr} has no two cases"
    pure (.cases (← d.termAt scope r.x) (← d.termAt scope link.x) (← d.termAt scope link.y)
      (← d.termAt scope r.z))
  | 51 =>
    pure (.ind (← d.motivesAt scope r.x) (← d.methodsAt scope r.y) (← d.termAt scope r.z))
  | 64 =>
    let face ← d.dimAt scope r.y
    let inner ← d.bind scope r.x
    pure (.plam face (← d.termAt inner r.z))
  | 65 =>
    let ends ← d.record r.y
    if ends.tag != 66 then invalid s!"the point at {addr} has no ends"
    pure (.papp (← d.termAt scope r.x) (← d.termAt scope ends.x) (← d.termAt scope ends.y)
      (← d.dimAt scope r.z))
  | 68 =>
    -- A product, the numeral that counts it, and the rest of the sum.
    if (← d.record r.y).tag != 2 then invalid s!"the sum at {addr} counts with no numeral"
    pure (.add (.mul (← d.termAt scope r.x) (← d.termAt scope r.y)) (← d.termAt scope r.z))
  | 69 => pure (.mul (← d.termAt scope r.x) (← d.termAt scope r.y))
  | 70 => pure (.order (← d.termAt scope r.x) (← d.termAt scope r.y))
  | 71 =>
    let link ← d.record r.y
    if link.tag != 53 then invalid s!"the induction at {addr} has no two methods"
    pure (.natrec (← d.termAt scope r.x) (← d.termAt scope link.x) (← d.termAt scope link.y)
      (← d.termAt scope r.z))
  | 72 =>
    if (← d.record r.x).tag != 70 then invalid s!"the proof at {addr} states no order"
    let given ← if r.y = 0 then pure none else pure (some (← d.termAt scope r.y))
    pure (.bound (← d.termAt scope r.x) given)
  | 73 => pure (.joint (← d.termAt scope r.x) (← d.termAt scope r.y))
  | 74 => pure (.scaled (← d.termAt scope r.x) (← d.termAt scope r.y))
  | 75 => pure (.refuted (← d.termAt scope r.x) (← d.termAt scope r.y))
  | 76 =>
    let line ← d.record r.x
    if line.tag != 64 || line.y != 0 then invalid s!"the transport at {addr} has no line of types"
    let face ← d.dimAt scope r.y
    let inner ← d.bind scope line.x
    pure (.tr (← d.termAt inner line.z) face (← d.termAt scope r.z))
  | 77 =>
    let tube ← d.record r.y
    if tube.tag != 78 then invalid s!"the composition at {addr} has no tube"
    pure (.comp (← d.termAt scope r.x) (← d.sidesAt scope tube.x tube.z) (← d.termAt scope r.z))
  | 84 | 85 | 86 | 87 => unsupported "a glued type"
  | tag => invalid s!"the record at {addr} with tag {tag} is no term"

partial def Dump.binderAt (d : Dump) (scope : List Nat) (r : Rec)
    (make : Term → Term → Term) : DM Term := do
  let dom ← d.termAt scope r.y
  let inner ← d.bind scope r.x
  pure (make dom (← d.termAt inner r.z))

/-- The entries (95) of a row: the type that a failure carries or nothing, the entry
before it and a numeral for its effect. -/
partial def Dump.rowAt (d : Dump) (scope : List Nat) (addr : Nat) :
    DM (List (Nat × Option Term)) := deeper do
  tick
  if addr = 0 then return []
  let r ← d.record addr
  if r.tag != 95 then invalid s!"the record at {addr} with tag {r.tag} is no entry of a row"
  let effect ← d.record r.z
  if effect.tag != 2 then invalid s!"the entry at {addr} has no effect"
  let held ← if r.x = 0 then pure none else pure (some (← d.termAt scope r.x))
  pure ((effect.x, held) :: (← d.rowAt scope r.y))

/-- The sides (61) of a tube: a face, the point under the dimension of the tube, and the
next side. -/
partial def Dump.sidesAt (d : Dump) (scope : List Nat) (key addr : Nat) :
    DM (List (DimT × Term)) := deeper do
  tick
  if addr = 0 then return []
  let r ← d.record addr
  if r.tag != 61 then invalid s!"the record at {addr} with tag {r.tag} is no side"
  let face ← d.dimAt scope r.x
  let inner ← d.bind scope key
  pure ((face, ← d.termAt inner r.y) :: (← d.sidesAt scope key r.z))

/-- The motives of an induction are links (53) of a motive, the next link and the sum. -/
partial def Dump.motivesAt (d : Dump) (scope : List Nat) (addr : Nat) :
    DM (List (Term × Nat)) := deeper do
  tick
  if addr = 0 then return []
  let r ← d.record addr
  if r.tag != 53 then invalid s!"the record at {addr} with tag {r.tag} is no motive"
  if (← d.record r.z).tag != 49 then invalid s!"the motive at {addr} names no sum"
  pure ((← d.termAt scope r.x, r.z) :: (← d.motivesAt scope r.y))

partial def Dump.methodsAt (d : Dump) (scope : List Nat) (addr : Nat) : DM (List Term) := deeper do
  tick
  if addr = 0 then return []
  let r ← d.record addr
  if r.tag != 53 then invalid s!"the record at {addr} with tag {r.tag} is no method"
  pure ((← d.termAt scope r.x) :: (← d.methodsAt scope r.y))

end

end Recheck
