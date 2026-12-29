import LyrenSoundness.Base
import Audit.F2Sound
import Audit.F2Model.Discrete
import Audit.F2Model.StrictId
import Audit.F2Model.IndexedMutual
import Audit.F2Model.HigherHIT
import Model.Minimal
import Model.Whnf.Canon2

/-!
# The theorems of the base

Kubus says that these hold without further axioms. The build of this file repeats the
check: it fails if a statement changes or if one of them rests on something else.
-/

open KubusCore KubusCore.Meta

/-- No closed term of a well-formed unit has the type `(A : U₀) → A`. -/
example (S : Sig) (t : Tm) (h : WfSig0 S) :
    ¬ HasTy0 S 0 .one [] t (.pi (.univ 0) (.var 0)) :=
  Model.consistent0 S t h

/-- The same for each unit that the checker accepts. -/
example (S : Sig) (t : Tm) (h : PLift (WfSig S)) (accepted : Kernel.checkSig S = .ok h) :
    ¬ HasTy0 S 0 .one [] t (.pi (.univ 0) (.var 0)) :=
  Model.kernel_consistent0 accepted t

/--
info: 'Model.consistent0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Model.consistent0

/--
info: 'Model.kernel_consistent0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Model.kernel_consistent0

/--
info: 'Model.Whnf.canonicity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Model.Whnf.canonicity

/--
No closed term is an element of a sum without constructors. The induction that has no
method would make of it an element of `(A : U₀) → A`.
-/
theorem no_element_of_empty (S : Sig) (d : Nat) (t : Tm) (h : WfSig S)
    (declared : S[d]? = some (.data { level := 0, params := [], ctors := [] })) :
    ¬ HasTy S 0 .one [] t (.data d .tnil) := fun element =>
  Model.consistent S _ h (LyrenSoundness.Base.all_of_empty declared element)

/--
info: 'no_element_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms no_element_of_empty
