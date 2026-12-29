import KubusCore

/-!
# What Kubus gives

Kubus has the cubical part of the theory: functions, pairs, paths, transport and
composition, glued types, universes and higher sums, with a checker that returns a
derivation. The names of this file are the only ones that the rest should use, so that a
change of the base shows here.

That no closed term has the type `(A : U₀) → A` is a theorem of its model, which needs
Mathlib. See `audit/`, which also draws from it that a sum without constructors has no
closed element.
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

/-- A sum without constructors: the empty type of the base. -/
def Base.emptySum : KubusCore.DataDecl := { level := 0, params := [], ctors := [] }

/--
An element of a sum without constructors gives an element of `(A : U₀) → A`, by the
induction that has no method. So what the base says of `(A : U₀) → A` holds of each empty
sum, and that is the form that the goal of this repository needs.
-/
theorem Base.all_of_empty {S : Base.Unit} {d : Nat} {t : KubusCore.Tm}
    (declared : S[d]? = some (.data Base.emptySum))
    (element : KubusCore.HasTy S 0 .one [] t (.data d .tnil)) :
    KubusCore.HasTy S 0 .one []
      (.lam (.univ 0) (.elim d .tnil (.var 1) .tnil t.shift)) (.pi (.univ 0) (.var 0)) := by
  have closed : KubusCore.Wf S 0 .one [] := .nil trivial
  have small : KubusCore.HasTy S 0 .one [] (.univ 0) (.univ 1) := .univ (by decide) closed
  have opened : KubusCore.Wf S 0 .one [.univ 0] := .cons small
  have result : KubusCore.HasTy S 0 .one [.univ 0] (.var 0) (.univ 0) := .var opened rfl
  have sum : KubusCore.HasTy S 0 .one [.univ 0] (.data d .tnil) (.univ 0) :=
    .data declared (by decide) (.nil opened)
  have motive : KubusCore.HasTy S 0 .one [.data d .tnil, .univ 0] (.var 1) (.univ 0) :=
    .var (.cons sum) rfl
  have moved : KubusCore.HasTy S 0 .one [.univ 0] t.shift (.data d .tnil) :=
    .wk small element
  exact .lam (.pi small (.cumul (by decide) result))
    (.elim declared rfl sum motive rfl rfl
      (fun c C b constructor _ => by simp [Base.emptySum] at constructor)
      (fun c C b k ψ e constructor _ _ => by simp [Base.emptySum] at constructor)
      moved)

end LyrenSoundness
