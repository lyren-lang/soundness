import LyrenSoundness.F2.Core
import Model.Minimal

/-!
# Stage 5 (F2): Consistency of the full cubical theory (`ua`/Glue, HITs, `1 ≤ 0`)

Combines `LyrenSoundness.F2.Core` (the verified F2 prelude with `Empty`, `Unit`, `Bool`,
`Nat`, `natAdd`, `natMul`, `le`, `idEquiv`, `ua` via `Glue`, `S1`, `Susp`, `Trunc`, and
2D `Torus`) with Kubus's cubical sets model (`Model.consistent`, `Model.kernel_consistent0`).

Every theorem here rests only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) — no `sorry`, no custom axioms.
-/

namespace Audit.F2

open KubusCore LyrenSoundness.F2

/-- In any well-formed F2 signature extending `f2Prelude`, no closed term proves `1 ≤ 0`. -/
theorem consistent_le {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (hWf : WfSig S) (t : Tm) :
    ¬ HasTy S 0 .one [] t le10 := fun ht =>
  Model.consistent S _ hWf (le10_to_all hExt ht)

/-- Goal theorem for F2: if `F2.checkUnit decls` accepts a user unit (which may use `ua`,
    `Glue`, `hcompU`, 1D/2D HITs, `Nat`, `Bool`, `Le`, etc.), then no closed term in
    `f2Prelude ++ decls` proves `1 ≤ 0`. -/
theorem checker_consistent {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) (t : Tm) :
    ¬ HasTy (f2Prelude ++ decls) 0 .one [] t le10 := by
  have hExt : (f2Prelude ++ decls).take f2Prelude.length = f2Prelude :=
    List.take_left
  exact consistent_le hExt (checkUnit_sound ok) t

/-- Likewise, no closed term of an accepted F2 unit inhabits `(A : U₀) → A`. -/
theorem checker_consistent_all {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) (t : Tm) :
    ¬ HasTy (f2Prelude ++ decls) 0 .one [] t (.pi (.univ 0) (.var 0)) :=
  Model.consistent _ t (checkUnit_sound ok)

/-- Likewise, no closed term of an accepted F2 unit inhabits `Empty`. -/
theorem checker_consistent_empty {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) (t : Tm) :
    ¬ HasTy (f2Prelude ++ decls) 0 .one [] t EmptyTy := fun ht => by
  have hExt : (f2Prelude ++ decls).take f2Prelude.length = f2Prelude := List.take_left
  have hEmpty : (f2Prelude ++ decls)[emptyIdx]? = some (.data LyrenSoundness.Base.emptySum) := by
    have h1 : ((f2Prelude ++ decls).take f2Prelude.length)[emptyIdx]? =
        (f2Prelude ++ decls)[emptyIdx]? := List.getElem?_take_of_lt (by decide)
    rw [← h1, hExt]; rfl
  exact Model.consistent _ _ (checkUnit_sound ok) (LyrenSoundness.Base.all_of_empty hEmpty ht)

/--
info: 'Audit.F2.consistent_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms consistent_le

/--
info: 'Audit.F2.checker_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms checker_consistent

/--
info: 'Audit.F2.checker_consistent_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms checker_consistent_all

/--
info: 'Audit.F2.checker_consistent_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms checker_consistent_empty

end Audit.F2
