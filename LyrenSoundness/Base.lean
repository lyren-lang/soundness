import KubusCore

/-!
# What Kubus gives

Kubus has the cubical part of the theory: functions, pairs, paths, transport and
composition, glued types, universes and higher sums, with a checker that returns a
derivation. The names of this file are the only ones that the rest should use, so that a
change of the base shows here.

That no closed term has the type `(A : U₀) → A` is a theorem of its model, which needs
Mathlib. See `audit/`.
-/

namespace LyrenSoundness

/-- The declarations that a unit consists of. -/
abbrev Base.Unit := KubusCore.Sig

/-- The rules hold for each declaration of the unit. -/
abbrev Base.Derivable (S : Base.Unit) : Prop := KubusCore.WfSig S

/-- What the checker of the base accepts has a derivation. -/
theorem Base.accepted_derivable {S : Base.Unit} {h : PLift (Base.Derivable S)}
    (accepted : KubusCore.Kernel.checkSig S = .ok h) : Base.Derivable S :=
  KubusCore.Kernel.checkSig_sound accepted

end LyrenSoundness
