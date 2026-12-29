import LyrenSoundness.F2.Core

/-!
# Executable F2 examples verified by `F2.checkUnit`

Demonstrates that `F2.checkUnit` (backed by Kubus's verified cubical kernel) accepts
genuine F2 declarations using `ua`/Glue, `transp` along `ua`, 1D and 2D HITs (`S1`,
`Susp`, `Trunc`, `Torus`), `Nat` arithmetic, and valid orders (`Le 2 5`), while rejecting
false orders (`1 ≤ 0`) and `(A : U₀) → A`.
-/

namespace LyrenSoundness.F2.Examples

open KubusCore LyrenSoundness.F2

/-- Boolean negation `not : Bool → Bool`. -/
def notBool : Entry :=
  .defn
    (.lam BoolTy (.elim boolIdx .tnil BoolTy (.tcons btrue (.tcons bfalse .tnil)) (.var 0)))
    (.arrow BoolTy BoolTy)

/-- `2 ≤ 5` is inhabited by `unitVal` (since `le 2 5` reduces to `Unit`). -/
def twoLeFive : Entry :=
  .defn unitVal (leApp (natLit 2) (natLit 5))

/-- `add 2 3 = 5` by reflexivity (`plam (natLit 5)`). -/
def addTwoThree : Entry :=
  .defn (.plam (natLit 5))
    (Tm.pathC NatTy (.app (.app (.const addIdx) (natLit 2)) (natLit 3)) (natLit 5))

/-- `mul 2 3 = 6` by reflexivity. -/
def mulTwoThree : Entry :=
  .defn (.plam (natLit 6))
    (Tm.pathC NatTy (.app (.app (.const mulIdx) (natLit 2)) (natLit 3)) (natLit 6))

/-- Circle loop as a path `Path S1 base base`. -/
def s1Loop : Entry :=
  let s1 := Tm.data s1Idx .tnil
  let base := Tm.con s1Idx 0 .tnil .tnil []
  .defn (.plam (.con s1Idx 1 .tnil .tnil [.var 0])) (Tm.pathC s1 base base)

/-- Propositional truncation `Trunc Bool` is a proposition (`isProp (Trunc Bool)`). -/
def truncBoolProp : Entry :=
  let tb := Tm.data truncIdx (.tcons BoolTy .tnil)
  .defn
    (.lam tb (.lam tb (.plam (.con truncIdx 1 (.tcons BoolTy .tnil)
      (.tcons (.var 1) (.tcons (.var 0) .tnil)) [.var 0]))))
    (.pi tb (.pi tb (Tm.pathC tb (.var 1) (.var 0))))

/-- Suspension meridian `merid true : Path (Susp Bool) north south`. -/
def suspMeridTrue : Entry :=
  let sb := Tm.data suspIdx (.tcons BoolTy .tnil)
  let north := Tm.con suspIdx 0 (.tcons BoolTy .tnil) .tnil []
  let south := Tm.con suspIdx 1 (.tcons BoolTy .tnil) .tnil []
  .defn (.plam (.con suspIdx 2 (.tcons BoolTy .tnil) (.tcons btrue .tnil) [.var 0]))
    (Tm.pathC sb north south)

/-- 2D torus surface `surf : PathP (j. Path Torus (l2 j) (l2 j)) l1 l1`. -/
def torusSurf : Entry :=
  let tor := Tm.data torusIdx .tnil
  let l1p := Tm.plam (.con torusIdx 1 .tnil .tnil [.var 0])
  let l2j := Tm.con torusIdx 2 .tnil .tnil [.var 0]
  .defn
    (.plam (.plam (.con torusIdx 3 .tnil .tnil [.var 0, .var 1])))
    (.path (Tm.pathC tor l2j l2j) l1p l1p)

/-- Transport along `ua (idEquiv Bool)` sends `true` to `true` up to a path (via `Glue`). -/
def uaIdPath : Entry :=
  let p := Tm.app (.app (.app (.const uaIdx) BoolTy) BoolTy) (.app (.const idEquivIdx) BoolTy)
  .defn p (Tm.pathC (.univ 0) BoolTy BoolTy)

/-- `transp` along `ua (idEquiv Bool)` on `true` inhabits `Bool`. -/
def uaIdTransp : Entry :=
  let p := Tm.app (.app (.app (.const uaIdx) BoolTy) BoolTy) (.app (.const idEquivIdx) BoolTy)
  .defn (.transp (.papp p (.var 0)) .zero btrue) BoolTy

def showcaseDecls : List Entry :=
  [ notBool, twoLeFive, addTwoThree, mulTwoThree, s1Loop,
    truncBoolProp, suspMeridTrue, torusSurf, uaIdPath, uaIdTransp ]

-- The F2 prelude itself is accepted by the verified checker.
#guard accepts []

-- The full F2 showcase unit (`ua`/Glue, `transp` along `ua`, `S1`, `Susp`, `Trunc`,
-- 2D `Torus`, `Nat` arithmetic, and `2 ≤ 5`) is accepted by the verified checker.
#guard accepts showcaseDecls

/-- False order `1 ≤ 0` cannot be inhabited by `unitVal`. -/
def badOneLeZero : List Entry :=
  [.defn unitVal le10]

#guard !accepts badOneLeZero

/-- False order `5 ≤ 3` cannot be inhabited by `unitVal`. -/
def badFiveLeThree : List Entry :=
  [.defn unitVal (leApp (natLit 5) (natLit 3))]

#guard !accepts badFiveLeThree

/-- `(A : U₀) → A` cannot be inhabited by `λ A. A`. -/
def badAll : List Entry :=
  [.defn (.lam (.univ 0) (.var 0)) (.pi (.univ 0) (.var 0))]

#guard !accepts badAll

end LyrenSoundness.F2.Examples
