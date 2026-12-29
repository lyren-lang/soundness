import LyrenSoundness.Base
import LyrenSoundness.BaseExamples
import LyrenSoundness.Numbers.Examples
import LyrenSoundness.Numbers.Induction
import LyrenSoundness.SetModel.Sound
import LyrenSoundness.F1.Checker
import LyrenSoundness.F1.Examples
import LyrenSoundness.F2.Core
import LyrenSoundness.F2.NumbersBridge
import LyrenSoundness.F2.Examples

/-!
# The axioms of each result

The build fails if one of these theorems rests on something else than it says here, such
as an unfinished proof (`sorryAx`).
-/

/-- info: 'LyrenSoundness.normal_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LyrenSoundness.normal_value

/-- info: 'LyrenSoundness.sameNumber_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LyrenSoundness.sameNumber_eq

/-- info: 'LyrenSoundness.Proves.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LyrenSoundness.Proves.sound

/-- info: 'LyrenSoundness.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LyrenSoundness.refuted_sound

/-- info: 'LyrenSoundness.no_proof_of_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LyrenSoundness.no_proof_of_empty

/-- info: 'LyrenSoundness.recur_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LyrenSoundness.recur_value

/--
info: 'LyrenSoundness.Base.accepted_derivable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.Base.accepted_derivable

/-- info: 'LyrenSoundness.Base.all_of_empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms LyrenSoundness.Base.all_of_empty

/--
info: 'LyrenSoundness.SetModel.consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.SetModel.consistent

/--
info: 'LyrenSoundness.F1.consistent_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F1.consistent_le

/--
info: 'LyrenSoundness.F1.consistent_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F1.consistent_all

/--
info: 'LyrenSoundness.F1.consistent_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F1.consistent_empty

/-- info: 'LyrenSoundness.F1.checkUnit_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LyrenSoundness.F1.checkUnit_sound

/--
info: 'LyrenSoundness.F1.checker_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F1.checker_consistent

/--
info: 'LyrenSoundness.F1.checker_consistent_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F1.checker_consistent_ok

/--
info: 'LyrenSoundness.F1.Examples.mainUnit_accepted' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F1.Examples.mainUnit_accepted

/--
info: 'LyrenSoundness.F1.Examples.mainUnit_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F1.Examples.mainUnit_consistent

/--
info: 'LyrenSoundness.F2.checkUnit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F2.checkUnit_sound

/--
info: 'LyrenSoundness.F2.le10_eq_empty' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F2.le10_eq_empty

/--
info: 'LyrenSoundness.F2.le10_to_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F2.le10_to_all

/--
info: 'LyrenSoundness.F2.le_gt_to_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F2.le_gt_to_all

/--
info: 'LyrenSoundness.F2.proves_order_inhabited' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F2.proves_order_inhabited

/--
info: 'LyrenSoundness.F2.refuted_order_to_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F2.refuted_order_to_all

/--
info: 'LyrenSoundness.F2.true_eq_false_to_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms LyrenSoundness.F2.true_eq_false_to_all
