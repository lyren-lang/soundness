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
