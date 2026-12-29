import LyrenSoundness.Base
import LyrenSoundness.BaseExamples
import LyrenSoundness.Numbers.Examples
import LyrenSoundness.Numbers.Induction
import LyrenSoundness.SetModel.Sound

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
