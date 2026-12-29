import LyrenSoundness.Base

/-!
# The checker of the base on small units

That nothing has the type `(A : U₀) → A` would say little if the checker accepted nothing.
It accepts the units below, and refuses the ones that claim too much. `#guard` runs the
checker as a program, so these lines trust the evaluator of Lean and are no theorems.
-/

namespace LyrenSoundness.Base

open KubusCore

/-- Whether the checker of the base accepts the unit. -/
def accepts (S : Base.Unit) : Bool := (Kernel.checkSig S).toBool

/-- The natural numbers: zero, and the successor of a number. -/
def natural : DataDecl := { level := 0, params := [], ctors := [
  { args := [], dims := 0, bnd := [] }, { args := [.recur], dims := 0, bnd := [] }] }

-- The empty sum, the naturals, and the function from the first into the second.
#guard accepts [.data emptySum, .data natural,
  .defn (.lam (.data 0 .tnil) (.elim 0 .tnil (.data 1 .tnil) .tnil (.var 0)))
    (.pi (.data 0 .tnil) (.data 1 .tnil))]

-- No number is an element of the empty sum.
#guard !accepts [.data emptySum, .data natural, .defn (.con 1 0 .tnil .tnil []) (.data 0 .tnil)]

-- The identity is no element of `(A : U₀) → A`, but it is one of `U₀ → U₀`.
#guard !accepts [.defn (.lam (.univ 0) (.var 0)) (.pi (.univ 0) (.var 0))]
#guard accepts [.defn (.lam (.univ 0) (.var 0)) (.pi (.univ 0) (.univ 0))]

end LyrenSoundness.Base
