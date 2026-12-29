import LyrenSoundness.SetModel.Rules
import LyrenSoundness.SetModel.Interp

/-!
# Soundness and consistency of the set model

Every derivable judgment in the core fragment (`SetModel.Rules`) holds in the set model
and is invariant under specializing interval variables from `a` to `0` or `1`.
Consequently, no closed term has type `(A : U₀) → A`.
-/

namespace LyrenSoundness.SetModel

attribute [local instance] Classical.propDecidable

open KubusCore KubusCore.Meta

/-! ## Semantic environments and judgments -/

/-- A term environment satisfies the types in `Γ` at interval assignment `ρ`. -/
def EnvOK (ρ : Nat → I.M4) : Ctx → (Nat → V) → Prop
  | [], _ => True
  | A :: Γ, γ => EnvOK ρ Γ (fun n => γ (n + 1)) ∧ γ 0 ∈ El (interp A ρ (fun n => γ (n + 1)))

theorem envOK_dshift (ρ : Nat → I.M4) (v : I.M4) (Γ : Ctx) (γ : Nat → V) :
    EnvOK (extI ρ v) Γ.dshift γ ↔ EnvOK ρ Γ γ := by
  induction Γ generalizing γ with
  | nil => rfl
  | cons A Γ ih =>
    simp only [Ctx.dshift, List.map_cons, EnvOK, interp_dshift]
    exact and_congr_left' (ih (fun n => γ (n + 1)))

/-- Semantic well-formedness of a context under cofibration `Φ`. -/
def SemWf (Φ : I) : Ctx → Prop
  | [] => True
  | A :: Γ =>
      SemWf Φ Γ ∧
      ∀ ρ γ, K3Asg ρ → Φ.eval ρ = .one → EnvOK ρ Γ γ →
        TyCode (interp A ρ γ) ∧ ∀ ρ', Refines ρ ρ' → interp A ρ γ = interp A ρ' γ

/-- Semantic typing: `A` is a valid type code, `t ∈ El A`, and both are invariant under
interval refinement. -/
def SemTy (Φ : I) (Γ : Ctx) (t A : Tm) : Prop :=
  SemWf Φ Γ ∧
  ∀ ρ γ, K3Asg ρ → Φ.eval ρ = .one → EnvOK ρ Γ γ →
    TyCode (interp A ρ γ) ∧
    interp t ρ γ ∈ El (interp A ρ γ) ∧
    ∀ ρ', Refines ρ ρ' → interp t ρ γ = interp t ρ' γ ∧ interp A ρ γ = interp A ρ' γ

/-- Semantic equality: both sides are semantically typed, equal, and invariant. -/
def SemEq (Φ : I) (Γ : Ctx) (t u A : Tm) : Prop :=
  SemWf Φ Γ ∧
  ∀ ρ γ, K3Asg ρ → Φ.eval ρ = .one → EnvOK ρ Γ γ →
    TyCode (interp A ρ γ) ∧
    interp t ρ γ ∈ El (interp A ρ γ) ∧
    interp u ρ γ ∈ El (interp A ρ γ) ∧
    interp t ρ γ = interp u ρ γ ∧
    ∀ ρ', Refines ρ ρ' →
      interp t ρ γ = interp t ρ' γ ∧
      interp u ρ γ = interp u ρ' γ ∧
      interp A ρ γ = interp A ρ' γ

/-! ## Basic context and judgment lemmas -/

theorem semWf_restrict {Φ Φ' : I} {Γ : Ctx} (hent : I.Entails Φ' Φ) (h : SemWf Φ Γ) :
    SemWf Φ' Γ := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih =>
    refine ⟨ih h.1, fun ρ γ hρ hΦ' hγ => h.2 ρ γ hρ (entails_iff.1 hent ρ hρ hΦ') hγ⟩

theorem semWf_dshift {Φ : I} {Γ : Ctx} (h : SemWf Φ Γ) : SemWf Φ.shift Γ.dshift := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih =>
    refine ⟨ih h.1, fun ρ γ hρ hΦs hγ => ?_⟩
    have hρtail : K3Asg (fun n => ρ (n + 1)) := fun n => hρ (n + 1)
    have hρeq : extI (fun n => ρ (n + 1)) (ρ 0) = ρ := by funext n; cases n <;> rfl
    have hΦs' : Φ.eval (fun n => ρ (n + 1)) = .one := by
      rw [← eval_shift_extI Φ (fun n => ρ (n + 1)) (ρ 0), hρeq]; exact hΦs
    have hγ' : EnvOK (fun n => ρ (n + 1)) Γ γ := by
      rw [← envOK_dshift (fun n => ρ (n + 1)) (ρ 0) Γ γ, hρeq]; exact hγ
    obtain ⟨hA, hAinv⟩ := h.2 (fun n => ρ (n + 1)) γ hρtail hΦs' hγ'
    have hAd : interp A.dshift ρ γ = interp A (fun n => ρ (n + 1)) γ := by
      calc interp A.dshift ρ γ
          = interp A.dshift (extI (fun n => ρ (n + 1)) (ρ 0)) γ := by rw [hρeq]
        _ = interp A (fun n => ρ (n + 1)) γ := interp_dshift A _ γ _
    refine ⟨hAd.symm ▸ hA, fun ρ' href => ?_⟩
    have hρ'eq : extI (fun n => ρ' (n + 1)) (ρ' 0) = ρ' := by funext n; cases n <;> rfl
    have hreftail : Refines (fun n => ρ (n + 1)) (fun n => ρ' (n + 1)) :=
      ⟨hρtail, fun n => href.2.1 (n + 1), fun n => href.2.2 (n + 1)⟩
    have hAd' : interp A.dshift ρ' γ = interp A (fun n => ρ' (n + 1)) γ := by
      calc interp A.dshift ρ' γ
          = interp A.dshift (extI (fun n => ρ' (n + 1)) (ρ' 0)) γ := by rw [hρ'eq]
        _ = interp A (fun n => ρ' (n + 1)) γ := interp_dshift A _ γ _
    rw [hAd, hAd']
    exact hAinv _ hreftail

theorem semWf_env_refines {Φ : I} {Γ : Ctx} (h : SemWf Φ Γ) {ρ ρ' : Nat → I.M4} {γ : Nat → V}
    (hΦ : Φ.eval ρ = .one) (hγ : EnvOK ρ Γ γ) (href : Refines ρ ρ') : EnvOK ρ' Γ γ := by
  induction Γ generalizing γ with
  | nil => trivial
  | cons A Γ ih =>
    refine ⟨ih h.1 hγ.1, ?_⟩
    have hAinv := (h.2 ρ (fun n => γ (n + 1)) href.1 hΦ hγ.1).2 ρ' href
    rw [← hAinv]
    exact hγ.2

theorem semWf_lookup {Φ : I} {Γ : Ctx} (h : SemWf Φ Γ) {ρ : Nat → I.M4} {γ : Nat → V}
    (hρ : K3Asg ρ) (hΦ : Φ.eval ρ = .one) (hγ : EnvOK ρ Γ γ) {x : Nat} {A : Tm}
    (hl : Γ.lookup x = some A) :
    TyCode (interp A ρ γ) ∧ γ x ∈ El (interp A ρ γ) ∧
      ∀ ρ', Refines ρ ρ' → interp A ρ γ = interp A ρ' γ := by
  induction Γ generalizing x A γ with
  | nil => cases hl
  | cons B Γ ih =>
    cases x with
    | zero =>
      simp only [Ctx.lookup, Option.some.injEq] at hl
      subst hl
      obtain ⟨hB, hBinv⟩ := h.2 ρ (fun n => γ (n + 1)) hρ hΦ hγ.1
      have hsh : ∀ ρ', interp B.shift ρ' γ = interp B ρ' (fun n => γ (n + 1)) := fun ρ' =>
        interp_ren B Nat.succ id ρ' γ
      rw [hsh ρ]
      refine ⟨hB, hγ.2, fun ρ' href => ?_⟩
      rw [hsh ρ']
      exact hBinv ρ' href
    | succ x =>
      simp only [Ctx.lookup, Option.map_eq_some_iff] at hl
      obtain ⟨A', hA', rfl⟩ := hl
      obtain ⟨hTy, hMem, hInv⟩ := ih h.1 hγ.1 hA'
      have hsh : ∀ ρ', interp A'.shift ρ' γ = interp A' ρ' (fun n => γ (n + 1)) := fun ρ' =>
        interp_ren A' Nat.succ id ρ' γ
      rw [hsh ρ]
      refine ⟨hTy, hMem, fun ρ' href => ?_⟩
      rw [hsh ρ']
      exact hInv ρ' href

theorem semEq_of_eq_left {Φ : I} {Γ : Ctx} {lhs rhs T : Tm} (hlhs : SemTy Φ Γ lhs T)
    (heq : ∀ ρ γ, K3Asg ρ → Φ.eval ρ = .one → EnvOK ρ Γ γ → interp lhs ρ γ = interp rhs ρ γ) :
    SemEq Φ Γ lhs rhs T := by
  refine ⟨hlhs.1, fun ρ γ hρ hΦ hγ => ?_⟩
  obtain ⟨hT, hmem, hinv⟩ := hlhs.2 ρ γ hρ hΦ hγ
  have hl := heq ρ γ hρ hΦ hγ
  refine ⟨hT, hmem, hl ▸ hmem, hl, fun ρ' href => ?_⟩
  obtain ⟨hli, hTi⟩ := hinv ρ' href
  have hΦ' := href.eval_one hΦ
  have hγ' := semWf_env_refines hlhs.1 hΦ hγ href
  have hr := heq ρ' γ href.2.1 hΦ' hγ'
  exact ⟨hli, hl.symm.trans (hli.trans hr), hTi⟩

/-! ## Defensive-check inversion helpers -/

theorem interp_univ_inv {l : Nat} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : TyCode (interp (.univ l) ρ γ)) :
    l ≤ maxLevel ∧ interp (.univ l) ρ γ = univC l := by
  unfold interp at h ⊢
  split at h
  · next hl => exact ⟨hl, if_pos hl⟩
  · exact absurd rfl (TyCode_ne_empty h)

theorem interp_pi_inv {A B : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp (.pi A B) ρ γ ≠ ZF.empty) :
    TyCode (interp A ρ γ) ∧
    interp (.pi A B) ρ γ = piC (interp A ρ γ) (fun x => interp B ρ (extE γ x)) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hA => exact ⟨hA, if_pos hA⟩
  · exact absurd rfl h

theorem interp_sigma_inv {A B : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp (.sigma A B) ρ γ ≠ ZF.empty) :
    TyCode (interp A ρ γ) ∧
    interp (.sigma A B) ρ γ = sigmaC (interp A ρ γ) (fun x => interp B ρ (extE γ x)) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hA => exact ⟨hA, if_pos hA⟩
  · exact absurd rfl h

theorem interp_path_inv {A a b : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp (.path A a b) ρ γ ≠ ZF.empty) :
    interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ ∧
    interp A (extI ρ .one) γ = interp A (extI ρ .a) γ ∧
    TyCode (interp A (extI ρ .a) γ) ∧
    interp (.path A a b) ρ γ = pathC (interp A (extI ρ .a) γ) (interp a ρ γ) (interp b ρ γ) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2.1, hc.2.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_ipi_inv {A : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp (.ipi A) ρ γ ≠ ZF.empty) :
    interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ ∧
    interp A (extI ρ .one) γ = interp A (extI ρ .a) γ ∧
    TyCode (interp A (extI ρ .a) γ) ∧
    interp (.ipi A) ρ γ = ipiC (interp A (extI ρ .a) γ) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2.1, hc.2.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_plam_inv {t : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp (.plam t) ρ γ ≠ ZF.empty) :
    interp t (extI ρ .zero) γ = interp t (extI ρ .a) γ ∧
    interp t (extI ρ .one) γ = interp t (extI ρ .a) γ ∧
    interp (.plam t) ρ γ = interp t (extI ρ .a) γ := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_transp_inv {A : Tm} {φ : I} {a : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp (.transp A φ a) ρ γ ≠ ZF.empty) :
    interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ ∧
    interp A (extI ρ .one) γ = interp A (extI ρ .a) γ ∧
    TyCode (interp A (extI ρ .a) γ) ∧
    interp a ρ γ ∈ El (interp A (extI ρ .a) γ) ∧
    interp (.transp A φ a) ρ γ = interp a ρ γ := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_hcomp_inv {A : Tm} {φ : I} {u a : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp (.hcomp A φ u a) ρ γ ≠ ZF.empty) :
    TyCode (interp A ρ γ) ∧
    interp a ρ γ ∈ El (interp A ρ γ) ∧
    (φ.eval ρ = .one →
      interp u (extI ρ .zero) γ = interp a ρ γ ∧
      interp u (extI ρ .a) γ = interp a ρ γ ∧
      interp u (extI ρ .one) γ = interp a ρ γ) ∧
    interp (.hcomp A φ u a) ρ γ = interp a ρ γ := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2.1, hc.2.2, if_pos hc⟩
  · exact absurd rfl h

theorem const_line_at {t : Tm} {ρ : Nat → I.M4} {γ : Nat → V} {v : I.M4} (hv : isK3 v)
    (h0 : interp t (extI ρ .zero) γ = interp t (extI ρ .a) γ)
    (h1 : interp t (extI ρ .one) γ = interp t (extI ρ .a) γ) :
    interp t (extI ρ v) γ = interp t (extI ρ .a) γ := by
  unfold isK3 at hv
  cases v with
  | zero => exact h0
  | a => rfl
  | b => exact absurd rfl hv
  | one => exact h1

theorem const_line_dinst {t : Tm} {ρ : Nat → I.M4} {γ : Nat → V} {r : I} (hρ : K3Asg ρ)
    (h0 : interp t (extI ρ .zero) γ = interp t (extI ρ .a) γ)
    (h1 : interp t (extI ρ .one) γ = interp t (extI ρ .a) γ) :
    interp (t.dinst r) ρ γ = interp t (extI ρ .a) γ := by
  rw [interp_dinst]
  exact const_line_at (eval_k3 hρ r) h0 h1

theorem interp_transp_of {A : Tm} {φ : I} {a : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h0 : interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ)
    (h1 : interp A (extI ρ .one) γ = interp A (extI ρ .a) γ)
    (hTy : TyCode (interp A (extI ρ .a) γ))
    (ha : interp a ρ γ ∈ El (interp A (extI ρ .a) γ)) :
    interp (.transp A φ a) ρ γ = interp a ρ γ :=
  if_pos ⟨h0, h1, hTy, ha⟩

theorem interp_hcomp_of {A : Tm} {φ : I} {u a : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (hTy : TyCode (interp A ρ γ))
    (ha : interp a ρ γ ∈ El (interp A ρ γ))
    (hu : φ.eval ρ = .one →
      interp u (extI ρ .zero) γ = interp a ρ γ ∧
      interp u (extI ρ .a) γ = interp a ρ γ ∧
      interp u (extI ρ .one) γ = interp a ρ γ) :
    interp (.hcomp A φ u a) ρ γ = interp a ρ γ :=
  if_pos ⟨hTy, ha, hu⟩

theorem interp_plam_of {t : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h0 : interp t (extI ρ .zero) γ = interp t (extI ρ .a) γ)
    (h1 : interp t (extI ρ .one) γ = interp t (extI ρ .a) γ) :
    interp (.plam t) ρ γ = interp t (extI ρ .a) γ :=
  if_pos ⟨h0, h1⟩

theorem interp_split_of {φ ψ : I} {t u : Tm} {ρ : Nat → I.M4} {γ : Nat → V} {v : V}
    (hor : φ.eval ρ = .one ∨ ψ.eval ρ = .one)
    (ht : φ.eval ρ = .one → interp t ρ γ = v)
    (hu : ψ.eval ρ = .one → interp u ρ γ = v) :
    interp (.split φ t ψ u) ρ γ = v := by
  change (if φ.eval ρ = .one ∧ ψ.eval ρ = .one then
      if interp t ρ γ = interp u ρ γ then interp t ρ γ else ZF.empty
    else if φ.eval ρ = .one then interp t ρ γ
    else if ψ.eval ρ = .one then interp u ρ γ
    else ZF.empty) = v
  rcases hor with hφ | hψ
  · by_cases hψ : ψ.eval ρ = .one
    · rw [if_pos ⟨hφ, hψ⟩, if_pos ((ht hφ).trans (hu hψ).symm), ht hφ]
    · rw [if_neg (fun h => hψ h.2), if_pos hφ, ht hφ]
  · by_cases hφ : φ.eval ρ = .one
    · rw [if_pos ⟨hφ, hψ⟩, if_pos ((ht hφ).trans (hu hψ).symm), ht hφ]
    · rw [if_neg (fun h => hφ h.1), if_neg hφ, if_pos hψ, hu hψ]

/-! ## Semantic evaluation of derived Kan operations (`transpFill`, `hfill`, `comp`) -/

private theorem eval_bind2 (r : I) (ρ : Nat → I.M4) (v w : I.M4) :
    (fun i => (Tm.bind2 r i).eval (extI (extI ρ v) w)) = extI ρ (r.eval (extI (extI ρ v) w)) := by
  funext i; cases i <;> rfl

theorem interp_transpFill_const {A : Tm} {φ : I} {a : Tm} {ρ : Nat → I.M4} {γ : Nat → V} {C : V}
    (hA : ∀ u, isK3 u → interp A (extI ρ u) γ = C) (hC : TyCode C) (ha : interp a ρ γ ∈ El C)
    {v : I.M4} (hv : isK3 v) :
    interp (Tm.transpFill A φ a) (extI ρ v) γ = interp a ρ γ := by
  unfold Tm.transpFill
  have hAt : ∀ w, isK3 w →
      interp (A.dsubst (Tm.bind2 (.and (.var 1) (.var 0)))) (extI (extI ρ v) w) γ = C := by
    intro w hw
    rw [interp_dsubst, eval_bind2]
    have hk : isK3 (v.meet w) := by
      unfold isK3 at hv hw ⊢; cases v <;> cases w <;> simp_all <;> decide
    exact hA (v.meet w) hk
  rw [interp_transp_of
    ((hAt .zero (by decide)).trans (hAt .a (by decide)).symm)
    ((hAt .one (by decide)).trans (hAt .a (by decide)).symm)
    ((hAt .a (by decide)).symm ▸ hC)
    (by rw [interp_dshift, hAt .a (by decide)]; exact ha),
    interp_dshift]

theorem interp_hfill_const {A : Tm} {φ : I} {u u0 : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (hρ : K3Asg ρ) (hA : TyCode (interp A ρ γ)) (hu0 : interp u0 ρ γ ∈ El (interp A ρ γ))
    (hu : φ.eval ρ = .one → ∀ w, isK3 w → interp u (extI ρ w) γ = interp u0 ρ γ)
    {v : I.M4} (hv : isK3 v) :
    interp (Tm.hfill A φ u u0) (extI ρ v) γ = interp u0 ρ γ := by
  unfold Tm.hfill
  have hk : ∀ w, isK3 w → isK3 (v.meet w) := fun w hw => by
    unfold isK3 at hv hw ⊢; cases v <;> cases w <;> simp_all <;> decide
  have hbranch : (I.or φ.shift (.neg (.var 0))).eval (extI ρ v) = .one → ∀ w, isK3 w →
      interp (Tm.split φ.shift.shift (u.dsubst (Tm.bind2 (.and (.var 1) (.var 0))))
        (.neg (.var 1)) u0.dshift.dshift) (extI (extI ρ v) w) γ = interp u0 ρ γ := by
    intro hface w hw
    have hface' : φ.eval ρ = .one ∨ v.neg = .one := by
      simp only [I.eval, eval_shift_extI] at hface
      exact (join_one_iff_k3 (eval_k3 hρ φ) (by unfold isK3 at hv ⊢; cases v <;> simp_all <;> decide)).1 hface
    have hor : φ.shift.shift.eval (extI (extI ρ v) w) = .one ∨
        (I.neg (.var 1)).eval (extI (extI ρ v) w) = .one := by
      rw [eval_shift_extI, eval_shift_extI]; exact hface'
    refine interp_split_of hor (fun hφs => ?_) (fun _ => ?_)
    · rw [eval_shift_extI, eval_shift_extI] at hφs
      rw [interp_dsubst, eval_bind2]
      exact hu hφs (v.meet w) (hk w hw)
    · rw [interp_dshift, interp_dshift]
  rw [interp_hcomp_of (by rw [interp_dshift]; exact hA) (by rw [interp_dshift, interp_dshift]; exact hu0)
    (fun hface => by
      rw [interp_dshift]
      exact ⟨hbranch hface .zero (by decide), hbranch hface .a (by decide), hbranch hface .one (by decide)⟩),
    interp_dshift]

theorem interp_comp_const {C : Tm} {ψ : I} {u u0 : Tm} {ρ : Nat → I.M4} {γ : Nat → V} {D : V}
    (hC : ∀ w, isK3 w → interp C (extI ρ w) γ = D) (hD : TyCode D) (hu0 : interp u0 ρ γ ∈ El D)
    (hu : ψ.eval ρ = .one → ∀ w, isK3 w → interp u (extI ρ w) γ = interp u0 ρ γ) :
    interp (Tm.comp C ψ u u0) ρ γ = interp u0 ρ γ := by
  unfold Tm.comp
  have hC1 : interp (C.dinst .one) ρ γ = D := by rw [interp_dinst]; exact hC .one (by decide)
  have hbase : interp (Tm.transp C .zero u0) ρ γ = interp u0 ρ γ :=
    interp_transp_of
      ((hC .zero (by decide)).trans (hC .a (by decide)).symm)
      ((hC .one (by decide)).trans (hC .a (by decide)).symm)
      ((hC .a (by decide)).symm ▸ hD)
      ((hC .a (by decide)).symm ▸ hu0)
  have htube : ψ.eval ρ = .one → ∀ w, isK3 w →
      interp (Tm.transp (C.dsubst (Tm.bind2 (.or (.var 1) (.var 0)))) (.var 0) u) (extI ρ w) γ =
      interp u0 ρ γ := by
    intro hψ w hw
    have hCm : ∀ m, isK3 m →
        interp (C.dsubst (Tm.bind2 (.or (.var 1) (.var 0)))) (extI (extI ρ w) m) γ = D := by
      intro m hm
      rw [interp_dsubst, eval_bind2]
      have hk : isK3 (w.join m) := by
        unfold isK3 at hw hm ⊢; cases w <;> cases m <;> simp_all <;> decide
      exact hC (w.join m) hk
    rw [interp_transp_of
      ((hCm .zero (by decide)).trans (hCm .a (by decide)).symm)
      ((hCm .one (by decide)).trans (hCm .a (by decide)).symm)
      ((hCm .a (by decide)).symm ▸ hD)
      (by rw [hCm .a (by decide), hu hψ w hw]; exact hu0),
      hu hψ w hw]
  rw [interp_hcomp_of (hC1.symm ▸ hD) (by rw [hC1, hbase]; exact hu0)
    (fun hψ => by
      rw [hbase]
      exact ⟨htube hψ .zero (by decide), htube hψ .a (by decide), htube hψ .one (by decide)⟩),
    hbase]

/-! ## Standalone proofs of the Kan computation rules -/

private theorem sound_transpPi {Φ : I} {Γ : Ctx} {A B : Tm} {φ : I} {u0 T : Tm}
    (ih : SemTy Φ Γ (.transp (.pi A B) φ u0) T) :
    SemEq Φ Γ (.transp (.pi A B) φ u0) (Tm.transpPi A B φ u0) T := by
  refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
  obtain ⟨h0, h1, hpiTy, hu0m, htrEq⟩ := interp_transp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hATya, hpiEqa⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
  obtain ⟨_, hpiEq0⟩ := interp_pi_inv (h0.symm ▸ TyCode_ne_empty hpiTy)
  obtain ⟨_, hpiEq1⟩ := interp_pi_inv (h1.symm ▸ TyCode_ne_empty hpiTy)
  obtain ⟨hA0, hB0⟩ := piC_inj (hpiEq0.symm.trans (h0.trans hpiEqa))
  obtain ⟨hA1, hB1⟩ := piC_inj (hpiEq1.symm.trans (h1.trans hpiEqa))
  have hAconst : ∀ w, isK3 w → interp A (extI ρ w) γ = interp A (extI ρ .a) γ :=
    fun w hw => const_line_at hw hA0 hA1
  have hBconst : ∀ x ∈ El (interp A (extI ρ .a) γ), ∀ w, isK3 w →
      interp B (extI ρ w) (extE γ x) = interp B (extI ρ .a) (extE γ x) := fun x hx w hw =>
    const_line_at hw (hB0 x (hA0.symm ▸ hx)) (hB1 x (hA1.symm ▸ hx))
  have hBWF := (WF_pi_inv (hpiEqa ▸ hpiTy)).2
  rw [hpiEqa, mem_El_piC] at hu0m
  obtain ⟨fv, hfv, hu0eq⟩ := hu0m
  rw [htrEq]
  unfold Tm.transpPi
  have hAd1 : interp (A.dinst .one) ρ γ = interp A (extI ρ .a) γ := by
    rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
  let wTm := Tm.transp (A.shift.dsubst (Tm.bind2 (.or (.var 1) (.neg (.var 0))))) (.or φ.shift (.var 0)) (.var 0)
  let w0Tm := Tm.transp (A.shift.dsubst fun | 0 => .neg (.var 0) | n + 1 => .var (n + 1)) φ (.var 0)
  have hlam : interp (Tm.lam (A.dinst .one)
      (Tm.transp (B.subst (fun | 0 => wTm | n + 1 => Tm.var (n + 1)) I.var) φ (Tm.app u0.shift w0Tm))) ρ γ =
      lamVal (El (interp A (extI ρ .a) γ)) fun x =>
        interp (Tm.transp (B.subst (fun | 0 => wTm | n + 1 => Tm.var (n + 1)) I.var) φ (Tm.app u0.shift w0Tm))
          ρ (extE γ x) := by
    change (if TyCode (interp (A.dinst .one) ρ γ) then _ else ZF.empty) = _
    rw [hAd1, if_pos hATya]
  change interp u0 ρ γ = interp (Tm.lam (A.dinst .one)
      (Tm.transp (B.subst (fun | 0 => wTm | n + 1 => Tm.var (n + 1)) I.var) φ (Tm.app u0.shift w0Tm))) ρ γ
  rw [hlam, hu0eq]
  apply lamVal_congr
  intro x hx
  have hw0 : interp w0Tm ρ (extE γ x) = x := by
    have hAt : ∀ v, isK3 v →
        interp (A.shift.dsubst fun | 0 => .neg (.var 0) | n + 1 => .var (n + 1)) (extI ρ v) (extE γ x) =
        interp A (extI ρ .a) γ := by
      intro v hv
      rw [interp_dsubst, interp_shift]
      have hfn : (fun i => (match i with | 0 => I.neg (.var 0) | n + 1 => .var (n + 1)).eval (extI ρ v)) =
          extI ρ v.neg := by funext i; cases i <;> rfl
      rw [hfn]
      exact hAconst v.neg (by unfold isK3 at hv ⊢; cases v <;> simp_all <;> decide)
    exact interp_transp_of
      ((hAt .zero (by decide)).trans (hAt .a (by decide)).symm)
      ((hAt .one (by decide)).trans (hAt .a (by decide)).symm)
      ((hAt .a (by decide)).symm ▸ hATya)
      (by rw [hAt .a (by decide)]; exact hx)
  have hw : ∀ u, isK3 u → interp wTm (extI ρ u) (extE γ x) = x := by
    intro u hu
    have hAt : ∀ m, isK3 m →
        interp (A.shift.dsubst (Tm.bind2 (.or (.var 1) (.neg (.var 0))))) (extI (extI ρ u) m) (extE γ x) =
        interp A (extI ρ .a) γ := by
      intro m hm
      rw [interp_dsubst, eval_bind2, interp_shift]
      have hk : isK3 (u.join m.neg) := by
        unfold isK3 at hu hm ⊢; cases u <;> cases m <;> simp_all <;> decide
      exact hAconst (u.join m.neg) hk
    exact interp_transp_of
      ((hAt .zero (by decide)).trans (hAt .a (by decide)).symm)
      ((hAt .one (by decide)).trans (hAt .a (by decide)).symm)
      ((hAt .a (by decide)).symm ▸ hATya)
      (by rw [hAt .a (by decide)]; exact hx)
  have hBsub : ∀ u, isK3 u →
      interp (B.subst (fun | 0 => wTm | n + 1 => Tm.var (n + 1)) I.var) (extI ρ u) (extE γ x) =
      interp B (extI ρ .a) (extE γ x) := by
    intro u hu
    rw [interp_subst]
    have hE : (fun n => interp (match n with | 0 => wTm | n + 1 => Tm.var (n + 1)) (extI ρ u) (extE γ x)) =
        extE γ x := by
      funext n; cases n with
      | zero => exact hw u hu
      | succ _ => rfl
    have hI : (fun i => (I.var i).eval (extI ρ u)) = extI ρ u := rfl
    rw [hI, hE, hBconst x hx u hu]
  have happ : interp (Tm.app u0.shift w0Tm) ρ (extE γ x) = fv x := by
    change appVal (interp u0.shift ρ (extE γ x)) (interp w0Tm ρ (extE γ x)) = fv x
    rw [interp_shift, hw0, hu0eq, appVal_lamVal hx]
  exact ((interp_transp_of
    ((hBsub .zero (by decide)).trans (hBsub .a (by decide)).symm)
    ((hBsub .one (by decide)).trans (hBsub .a (by decide)).symm)
    ((hBsub .a (by decide)).symm ▸ hBWF x hx)
    (by rw [hBsub .a (by decide), happ]; exact hfv x hx)).trans happ).symm

private theorem sound_transpSigma {Φ : I} {Γ : Ctx} {A B : Tm} {φ : I} {u0 T : Tm}
    (ih : SemTy Φ Γ (.transp (.sigma A B) φ u0) T) :
    SemEq Φ Γ (.transp (.sigma A B) φ u0) (Tm.transpSigma A B φ u0) T := by
  refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
  obtain ⟨h0, h1, hsgTy, hu0m, htrEq⟩ := interp_transp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hATya, hsgEqa⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
  obtain ⟨_, hsgEq0⟩ := interp_sigma_inv (h0.symm ▸ TyCode_ne_empty hsgTy)
  obtain ⟨_, hsgEq1⟩ := interp_sigma_inv (h1.symm ▸ TyCode_ne_empty hsgTy)
  obtain ⟨hA0, hB0⟩ := sigmaC_inj (hsgEq0.symm.trans (h0.trans hsgEqa))
  obtain ⟨hA1, hB1⟩ := sigmaC_inj (hsgEq1.symm.trans (h1.trans hsgEqa))
  have hAconst : ∀ w, isK3 w → interp A (extI ρ w) γ = interp A (extI ρ .a) γ :=
    fun w hw => const_line_at hw hA0 hA1
  have hBWF := (WF_sigma_inv (hsgEqa ▸ hsgTy)).2
  rw [hsgEqa, mem_El_sigmaC] at hu0m
  obtain ⟨x, hx, y, hy, hu0eq⟩ := hu0m
  have hfst : interp (.fst u0) ρ γ = x := by simp only [interp, hu0eq, fstVal_pairVal]
  have hsnd : interp (.snd u0) ρ γ = y := by simp only [interp, hu0eq, sndVal_pairVal]
  have hBconst : ∀ w, isK3 w → interp B (extI ρ w) (extE γ x) = interp B (extI ρ .a) (extE γ x) :=
    fun w hw => const_line_at hw (hB0 x (hA0.symm ▸ hx)) (hB1 x (hA1.symm ▸ hx))
  have htr1 : interp (.transp A φ (.fst u0)) ρ γ = x := by
    rw [interp_transp_of hA0 hA1 hATya (hfst.symm ▸ hx), hfst]
  have hfill : ∀ w, isK3 w → interp (Tm.transpFill A φ (.fst u0)) (extI ρ w) γ = x := fun w hw => by
    rw [interp_transpFill_const hAconst hATya (hfst.symm ▸ hx) hw, hfst]
  have hBsub : ∀ w, isK3 w →
      interp (B.subst (fun | 0 => Tm.transpFill A φ (.fst u0) | n + 1 => .var n) I.var) (extI ρ w) γ =
      interp B (extI ρ .a) (extE γ x) := fun w hw => by
    rw [interp_subst]
    have hE : (fun n => interp (match n with
        | 0 => Tm.transpFill A φ (.fst u0) | n + 1 => Tm.var n) (extI ρ w) γ) = extE γ x := by
      funext n; cases n with
      | zero => exact hfill w hw
      | succ _ => rfl
    have hI : (fun i => (I.var i).eval (extI ρ w)) = extI ρ w := rfl
    rw [hI, hE, hBconst w hw]
  have htr2 : interp (.transp (B.subst (fun | 0 => Tm.transpFill A φ (.fst u0) | n + 1 => .var n) I.var) φ (.snd u0)) ρ γ = y := by
    rw [interp_transp_of
      ((hBsub .zero (by decide)).trans (hBsub .a (by decide)).symm)
      ((hBsub .one (by decide)).trans (hBsub .a (by decide)).symm)
      ((hBsub .a (by decide)).symm ▸ hBWF x hx)
      (by rw [hBsub .a (by decide), hsnd]; exact hy), hsnd]
  rw [htrEq, hu0eq]
  unfold Tm.transpSigma
  change pairVal x y = pairVal (interp (.transp A φ (.fst u0)) ρ γ)
    (interp (.transp (B.subst (fun | 0 => Tm.transpFill A φ (.fst u0) | n + 1 => .var n) I.var) φ (.snd u0)) ρ γ)
  rw [htr1, htr2]

private theorem sound_transpPath {Φ : I} {Γ : Ctx} {A a b : Tm} {φ : I} {p0 T : Tm}
    (ih : SemTy Φ Γ (.transp (.path A a b) φ p0) T) :
    SemEq Φ Γ (.transp (.path A a b) φ p0) (Tm.transpPath A a b φ p0) T := by
  refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
  obtain ⟨h0, h1, hPTy, hp0m, htrEq⟩ := interp_transp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hAa0, hAa1, hATya, hPEqa⟩ := interp_path_inv (TyCode_ne_empty hPTy)
  obtain ⟨hA00, hA01, _, hPEq0⟩ := interp_path_inv (h0.symm ▸ TyCode_ne_empty hPTy)
  obtain ⟨hA10, hA11, _, hPEq1⟩ := interp_path_inv (h1.symm ▸ TyCode_ne_empty hPTy)
  obtain ⟨hAeq0, ha0, hb0⟩ := pathC_inj (hPEq0.symm.trans (h0.trans hPEqa))
  obtain ⟨hAeq1, ha1, hb1⟩ := pathC_inj (hPEq1.symm.trans (h1.trans hPEqa))
  have hAall : ∀ u v, isK3 u → isK3 v →
      interp A (extI (extI ρ u) v) γ = interp A (extI (extI ρ .a) .a) γ := by
    intro u v hu hv
    unfold isK3 at hu; cases u with
    | zero => rw [const_line_at hv hA00 hA01, hAeq0]
    | a => exact const_line_at hv hAa0 hAa1
    | one => rw [const_line_at hv hA10 hA11, hAeq1]
    | b => exact absurd rfl hu
  have haconst : ∀ u, isK3 u → interp a (extI ρ u) γ = interp a (extI ρ .a) γ :=
    fun u hu => const_line_at hu ha0 ha1
  have hbconst : ∀ u, isK3 u → interp b (extI ρ u) γ = interp b (extI ρ .a) γ :=
    fun u hu => const_line_at hu hb0 hb1
  rw [hPEqa, mem_El_pathC] at hp0m
  obtain ⟨hp0A, hp0a, hp0b⟩ := hp0m
  rw [htrEq]
  unfold Tm.transpPath
  let CTm := A.dsubst fun | 0 => .var 1 | 1 => .var 0 | n + 2 => .var (n + 2)
  let ins1 : Nat → I := fun | 0 => .var 0 | n + 1 => .var (n + 2)
  let sysTm := Tm.split φ.shift.shift (Tm.papp p0.dshift.dshift (.var 1)) (.or (.neg (.var 1)) (.var 1))
    (Tm.split (.neg (.var 1)) (a.dsubst ins1) (.var 1) (b.dsubst ins1))
  have hcompV : ∀ v, isK3 v →
      interp (Tm.comp CTm (.or φ.shift (.or (.neg (.var 0)) (.var 0))) sysTm
        (Tm.papp p0.dshift (.var 0))) (extI ρ v) γ = interp p0 ρ γ := by
    intro v hv
    have hbaseEq : interp (Tm.papp p0.dshift (.var 0)) (extI ρ v) γ = interp p0 ρ γ := by
      simp only [interp, interp_dshift]
    have hC : ∀ u, isK3 u → interp CTm (extI (extI ρ v) u) γ = interp A (extI (extI ρ .a) .a) γ := by
      intro u hu
      rw [interp_dsubst]
      have hswap : (fun i => (match i with | 0 => I.var 1 | 1 => .var 0 | n + 2 => .var (n + 2)).eval
          (extI (extI ρ v) u)) = extI (extI ρ u) v := by
        funext i; match i with | 0 => rfl | 1 => rfl | n + 2 => rfl
      rw [hswap, hAall u v hu hv]
    have hsys : (I.or φ.shift (.or (.neg (.var 0)) (.var 0))).eval (extI ρ v) = .one →
        ∀ u, isK3 u → interp sysTm (extI (extI ρ v) u) γ = interp (Tm.papp p0.dshift (.var 0)) (extI ρ v) γ := by
      intro hface u hu
      rw [hbaseEq]
      have hins1 : (fun i => (ins1 i).eval (extI (extI ρ v) u)) = extI ρ u := by
        funext i; cases i <;> rfl
      have hdisj : φ.shift.shift.eval (extI (extI ρ v) u) = .one ∨
          (I.or (.neg (.var 1)) (.var 1)).eval (extI (extI ρ v) u) = .one := by
        rw [eval_shift_extI, eval_shift_extI]
        simp only [I.eval, eval_shift_extI] at hface ⊢
        exact (join_one_iff_k3 (eval_k3 hρ φ)
          (by change isK3 (v.neg.join v); unfold isK3 at hv ⊢; cases v <;> simp_all <;> decide)).1 hface
      refine interp_split_of hdisj (fun _ => ?_) (fun hvv => ?_)
      · simp only [interp, interp_dshift]
      · have hv01 : (I.neg (.var 1)).eval (extI (extI ρ v) u) = .one ∨
            (I.var 1).eval (extI (extI ρ v) u) = .one :=
          (join_one_iff_k3 (by change isK3 v.neg; unfold isK3 at hv ⊢; cases v <;> simp_all <;> decide) hv).1 hvv
        refine interp_split_of hv01 (fun _ => ?_) (fun _ => ?_)
        · rw [interp_dsubst, hins1, haconst u hu, ← hp0a]
        · rw [interp_dsubst, hins1, hbconst u hu, ← hp0b]
    rw [interp_comp_const hC hATya (hbaseEq.symm ▸ hp0A) hsys, hbaseEq]
  exact ((interp_plam_of
    ((hcompV .zero (by decide)).trans (hcompV .a (by decide)).symm)
    ((hcompV .one (by decide)).trans (hcompV .a (by decide)).symm)).trans
    (hcompV .a (by decide))).symm

private theorem sound_transpIPi {Φ : I} {Γ : Ctx} {A : Tm} {φ : I} {u0 T : Tm}
    (ih : SemTy Φ Γ (.transp (.ipi A) φ u0) T) :
    SemEq Φ Γ (.transp (.ipi A) φ u0) (Tm.transpIPi A φ u0) T := by
  refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
  obtain ⟨h0, h1, hITy, hu0m, htrEq⟩ := interp_transp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hAa0, hAa1, hATya, hIEqa⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
  obtain ⟨hA00, hA01, _, hIEq0⟩ := interp_ipi_inv (h0.symm ▸ TyCode_ne_empty hITy)
  obtain ⟨hA10, hA11, _, hIEq1⟩ := interp_ipi_inv (h1.symm ▸ TyCode_ne_empty hITy)
  have hAeq0 := ipiC_inj (hIEq0.symm.trans (h0.trans hIEqa))
  have hAeq1 := ipiC_inj (hIEq1.symm.trans (h1.trans hIEqa))
  have hAall : ∀ u v, isK3 u → isK3 v →
      interp A (extI (extI ρ u) v) γ = interp A (extI (extI ρ .a) .a) γ := by
    intro u v hu hv
    unfold isK3 at hu; cases u with
    | zero => rw [const_line_at hv hA00 hA01, hAeq0]
    | a => exact const_line_at hv hAa0 hAa1
    | one => rw [const_line_at hv hA10 hA11, hAeq1]
    | b => exact absurd rfl hu
  rw [hIEqa, El_ipiC] at hu0m
  rw [htrEq]
  unfold Tm.transpIPi
  let CTm := A.dsubst fun | 0 => .var 1 | 1 => .var 0 | n + 2 => .var (n + 2)
  have htrV : ∀ v, isK3 v →
      interp (Tm.transp CTm φ.shift (Tm.papp u0.dshift (.var 0))) (extI ρ v) γ = interp u0 ρ γ := by
    intro v hv
    have hC : ∀ u, isK3 u → interp CTm (extI (extI ρ v) u) γ = interp A (extI (extI ρ .a) .a) γ := by
      intro u hu
      rw [interp_dsubst]
      have hswap : (fun i => (match i with | 0 => I.var 1 | 1 => .var 0 | n + 2 => .var (n + 2)).eval
          (extI (extI ρ v) u)) = extI (extI ρ u) v := by
        funext i; match i with | 0 => rfl | 1 => rfl | n + 2 => rfl
      rw [hswap, hAall u v hu hv]
    have hbase : interp (Tm.papp u0.dshift (.var 0)) (extI ρ v) γ = interp u0 ρ γ := by
      simp only [interp, interp_dshift]
    rw [interp_transp_of
      ((hC .zero (by decide)).trans (hC .a (by decide)).symm)
      ((hC .one (by decide)).trans (hC .a (by decide)).symm)
      ((hC .a (by decide)).symm ▸ hATya)
      (by rw [hC .a (by decide), hbase]; exact hu0m), hbase]
  exact ((interp_plam_of
    ((htrV .zero (by decide)).trans (htrV .a (by decide)).symm)
    ((htrV .one (by decide)).trans (htrV .a (by decide)).symm)).trans
    (htrV .a (by decide))).symm

private theorem sound_hcompIPi {Φ : I} {Γ : Ctx} {A : Tm} {φ : I} {u u0 T : Tm}
    (ih : SemTy Φ Γ (.hcomp (.ipi A) φ u u0) T) :
    SemEq Φ Γ (.hcomp (.ipi A) φ u u0) (Tm.hcompIPi A φ u u0) T := by
  refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
  obtain ⟨hITy, hu0m, htube, hhcEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hA0, hA1, hATy, hIEq⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
  rw [hIEq, El_ipiC] at hu0m
  rw [hhcEq]
  unfold Tm.hcompIPi
  let ins1 : Nat → I := fun | 0 => .var 0 | n + 1 => .var (n + 2)
  have hhcV : ∀ v, isK3 v →
      interp (Tm.hcomp A φ.shift (Tm.papp (u.dsubst ins1) (.var 1))
        (Tm.papp u0.dshift (.var 0))) (extI ρ v) γ = interp u0 ρ γ := by
    intro v hv
    have hAv : interp A (extI ρ v) γ = interp A (extI ρ .a) γ := const_line_at hv hA0 hA1
    have hbase : interp (Tm.papp u0.dshift (.var 0)) (extI ρ v) γ = interp u0 ρ γ := by
      simp only [interp, interp_dshift]
    have hins1 : ∀ w, (fun i => (ins1 i).eval (extI (extI ρ v) w)) = extI ρ w := fun w => by
      funext i; cases i <;> rfl
    rw [interp_hcomp_of (hAv.symm ▸ hATy) (by rw [hAv, hbase]; exact hu0m) (fun hφs => by
      rw [eval_shift_extI] at hφs
      obtain ⟨hu0', hua', hu1'⟩ := htube hφs
      rw [hbase]
      exact ⟨by change interp (u.dsubst ins1) _ _ = _; rw [interp_dsubst, hins1]; exact hu0',
             by change interp (u.dsubst ins1) _ _ = _; rw [interp_dsubst, hins1]; exact hua',
             by change interp (u.dsubst ins1) _ _ = _; rw [interp_dsubst, hins1]; exact hu1'⟩),
      hbase]
  exact ((interp_plam_of
    ((hhcV .zero (by decide)).trans (hhcV .a (by decide)).symm)
    ((hhcV .one (by decide)).trans (hhcV .a (by decide)).symm)).trans
    (hhcV .a (by decide))).symm

private theorem sound_hcompPi {Φ : I} {Γ : Ctx} {A B : Tm} {φ : I} {u u0 T : Tm}
    (ih : SemTy Φ Γ (.hcomp (.pi A B) φ u u0) T) :
    SemEq Φ Γ (.hcomp (.pi A B) φ u u0) (Tm.hcompPi A B φ u u0) T := by
  refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
  obtain ⟨hpiTy, hu0m, htube, hhcEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hATy, hpiEq⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
  have hBWF := (WF_pi_inv (hpiEq ▸ hpiTy)).2
  rw [hpiEq, mem_El_piC] at hu0m
  obtain ⟨fv, hfv, hu0eq⟩ := hu0m
  rw [hhcEq]
  unfold Tm.hcompPi
  change interp u0 ρ γ =
    if TyCode (interp A ρ γ) then
      lamVal (El (interp A ρ γ)) fun x =>
        interp (Tm.hcomp B φ (Tm.app u.shift (.var 0)) (Tm.app u0.shift (.var 0))) ρ (extE γ x)
    else ZF.empty
  rw [if_pos hATy, hu0eq]
  apply lamVal_congr
  intro x hx
  have hbase : interp (Tm.app u0.shift (.var 0)) ρ (extE γ x) = fv x := by
    change appVal (interp u0.shift ρ (extE γ x)) x = fv x
    rw [interp_shift, hu0eq, appVal_lamVal hx]
  have hsub : interp (Tm.hcomp B φ (Tm.app u.shift (.var 0)) (Tm.app u0.shift (.var 0))) ρ (extE γ x) = fv x := by
    rw [interp_hcomp_of (hBWF x hx) (hbase.symm ▸ hfv x hx) (fun hφ => by
      obtain ⟨hu0', hua', hu1'⟩ := htube hφ
      rw [hbase]
      have hstep : ∀ w, interp u (extI ρ w) γ = interp u0 ρ γ →
          interp (Tm.app u.shift (.var 0)) (extI ρ w) (extE γ x) = fv x := fun w hw => by
        change appVal (interp u.shift (extI ρ w) (extE γ x)) x = fv x
        rw [interp_shift, hw, hu0eq, appVal_lamVal hx]
      exact ⟨hstep .zero hu0', hstep .a hua', hstep .one hu1'⟩), hbase]
  exact hsub.symm

private theorem sound_hcompSigma {Φ : I} {Γ : Ctx} {A B : Tm} {φ : I} {u u0 T : Tm}
    (ih : SemTy Φ Γ (.hcomp (.sigma A B) φ u u0) T) :
    SemEq Φ Γ (.hcomp (.sigma A B) φ u u0) (Tm.hcompSigma A B φ u u0) T := by
  refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
  obtain ⟨hsgTy, hu0m, htube, hhcEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hATy, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
  have hBWF := (WF_sigma_inv (hsgEq ▸ hsgTy)).2
  rw [hsgEq, mem_El_sigmaC] at hu0m
  obtain ⟨x, hx, y, hy, hu0eq⟩ := hu0m
  have hfst : interp (.fst u0) ρ γ = x := by simp only [interp, hu0eq, fstVal_pairVal]
  have hsnd : interp (.snd u0) ρ γ = y := by simp only [interp, hu0eq, sndVal_pairVal]
  have hufst : φ.eval ρ = .one → ∀ w, isK3 w → interp (.fst u) (extI ρ w) γ = x := by
    intro hφ w hw
    obtain ⟨hu0', hua', hu1'⟩ := htube hφ
    have huw : interp u (extI ρ w) γ = interp u0 ρ γ := by
      unfold isK3 at hw; cases w with
      | zero => exact hu0' | a => exact hua' | one => exact hu1' | b => exact absurd rfl hw
    simp only [interp, huw, hu0eq, fstVal_pairVal]
  have husnd : φ.eval ρ = .one → ∀ w, isK3 w → interp (.snd u) (extI ρ w) γ = y := by
    intro hφ w hw
    obtain ⟨hu0', hua', hu1'⟩ := htube hφ
    have huw : interp u (extI ρ w) γ = interp u0 ρ γ := by
      unfold isK3 at hw; cases w with
      | zero => exact hu0' | a => exact hua' | one => exact hu1' | b => exact absurd rfl hw
    simp only [interp, huw, hu0eq, sndVal_pairVal]
  have hhc1 : interp (.hcomp A φ (.fst u) (.fst u0)) ρ γ = x := by
    rw [interp_hcomp_of hATy (hfst.symm ▸ hx) (fun hφ => by
      rw [hfst]
      exact ⟨hufst hφ .zero (by decide), hufst hφ .a (by decide), hufst hφ .one (by decide)⟩), hfst]
  have hfill : ∀ w, isK3 w → interp (Tm.hfill A φ (.fst u) (.fst u0)) (extI ρ w) γ = x := fun w hw => by
    rw [interp_hfill_const hρ hATy (hfst.symm ▸ hx) (fun hφ v hv => (hufst hφ v hv).trans hfst.symm) hw, hfst]
  have hBsub : ∀ w, isK3 w →
      interp (B.dshift.subst (fun | 0 => Tm.hfill A φ (.fst u) (.fst u0) | n + 1 => .var n) I.var)
        (extI ρ w) γ = interp B ρ (extE γ x) := fun w hw => by
    rw [interp_subst]
    have hE : (fun n => interp (match n with
        | 0 => Tm.hfill A φ (.fst u) (.fst u0) | n + 1 => Tm.var n) (extI ρ w) γ) = extE γ x := by
      funext n; cases n with
      | zero => exact hfill w hw
      | succ _ => rfl
    rw [hE]
    exact interp_dshift B ρ (extE γ x) w
  have hhc2 : interp (Tm.comp (B.dshift.subst (fun | 0 => Tm.hfill A φ (.fst u) (.fst u0) | n + 1 => .var n) I.var)
      φ (.snd u) (.snd u0)) ρ γ = y := by
    rw [interp_comp_const hBsub (hBWF x hx) (hsnd.symm ▸ hy)
      (fun hφ w hw => (husnd hφ w hw).trans hsnd.symm), hsnd]
  rw [hhcEq, hu0eq]
  unfold Tm.hcompSigma
  change pairVal x y = pairVal (interp (.hcomp A φ (.fst u) (.fst u0)) ρ γ)
    (interp (Tm.comp (B.dshift.subst (fun | 0 => Tm.hfill A φ (.fst u) (.fst u0) | n + 1 => .var n) I.var)
      φ (.snd u) (.snd u0)) ρ γ)
  rw [hhc1, hhc2]

private theorem sound_hcompPath {Φ : I} {Γ : Ctx} {A a b : Tm} {φ : I} {u p0 T : Tm}
    (ih : SemTy Φ Γ (.hcomp (.path A a b) φ u p0) T) :
    SemEq Φ Γ (.hcomp (.path A a b) φ u p0) (Tm.hcompPath A a b φ u p0) T := by
  refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
  obtain ⟨hPTy, hp0m, htube, hhcEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hA0, hA1, hATy, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
  rw [hPEq, mem_El_pathC] at hp0m
  obtain ⟨hp0A, hp0a, hp0b⟩ := hp0m
  rw [hhcEq]
  unfold Tm.hcompPath
  let ins1 : Nat → I := fun | 0 => .var 0 | n + 1 => .var (n + 2)
  let sysTm := Tm.split φ.shift.shift (Tm.papp (u.dsubst ins1) (.var 1)) (.or (.neg (.var 1)) (.var 1))
    (Tm.split (.neg (.var 1)) a.dshift.dshift (.var 1) b.dshift.dshift)
  have hhcV : ∀ v, isK3 v →
      interp (Tm.hcomp A (.or φ.shift (.or (.neg (.var 0)) (.var 0))) sysTm
        (Tm.papp p0.dshift (.var 0))) (extI ρ v) γ = interp p0 ρ γ := by
    intro v hv
    have hAv : interp A (extI ρ v) γ = interp A (extI ρ .a) γ := const_line_at hv hA0 hA1
    have hbaseEq : interp (Tm.papp p0.dshift (.var 0)) (extI ρ v) γ = interp p0 ρ γ := by
      simp only [interp, interp_dshift]
    have hsys : (I.or φ.shift (.or (.neg (.var 0)) (.var 0))).eval (extI ρ v) = .one →
        ∀ w, isK3 w → interp sysTm (extI (extI ρ v) w) γ = interp p0 ρ γ := by
      intro hface w hw
      have hins1 : (fun i => (ins1 i).eval (extI (extI ρ v) w)) = extI ρ w := by
        funext i; cases i <;> rfl
      have hdisj : φ.shift.shift.eval (extI (extI ρ v) w) = .one ∨
          (I.or (.neg (.var 1)) (.var 1)).eval (extI (extI ρ v) w) = .one := by
        rw [eval_shift_extI, eval_shift_extI]
        simp only [I.eval, eval_shift_extI] at hface ⊢
        exact (join_one_iff_k3 (eval_k3 hρ φ)
          (by change isK3 (v.neg.join v); unfold isK3 at hv ⊢; cases v <;> simp_all <;> decide)).1 hface
      refine interp_split_of hdisj (fun hφs => ?_) (fun hvv => ?_)
      · rw [eval_shift_extI, eval_shift_extI] at hφs
        obtain ⟨hu0', hua', hu1'⟩ := htube hφs
        change interp (u.dsubst ins1) (extI (extI ρ v) w) γ = interp p0 ρ γ
        rw [interp_dsubst, hins1]
        unfold isK3 at hw; cases w with
        | zero => exact hu0' | a => exact hua' | one => exact hu1' | b => exact absurd rfl hw
      · have hv01 : (I.neg (.var 1)).eval (extI (extI ρ v) w) = .one ∨
            (I.var 1).eval (extI (extI ρ v) w) = .one :=
          (join_one_iff_k3 (by change isK3 v.neg; unfold isK3 at hv ⊢; cases v <;> simp_all <;> decide) hv).1 hvv
        refine interp_split_of hv01 (fun _ => ?_) (fun _ => ?_)
        · rw [interp_dshift, interp_dshift, ← hp0a]
        · rw [interp_dshift, interp_dshift, ← hp0b]
    rw [interp_hcomp_of (hAv.symm ▸ hATy) (by rw [hAv, hbaseEq]; exact hp0A) (fun hface => by
      rw [hbaseEq]
      exact ⟨hsys hface .zero (by decide), hsys hface .a (by decide), hsys hface .one (by decide)⟩),
      hbaseEq]
  exact ((interp_plam_of
    ((hhcV .zero (by decide)).trans (hhcV .a (by decide)).symm)
    ((hhcV .one (by decide)).trans (hhcV .a (by decide)).symm)).trans
    (hhcV .a (by decide))).symm

/-! ## No-confusion helper -/

private theorem headClash_absurd {X Y : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (hcl : X.headClash Y = true) (hX : TyCode (interp X ρ γ)) (heq : interp X ρ γ = interp Y ρ γ) :
    False := by
  have htag : ∀ Z : Tm, ∀ h k, Z.tyHead = some (h, k) → TyCode (interp Z ρ γ) →
      (h = 0 ∧ codeTag (interp Z ρ γ) = tagPi) ∨
      (h = 1 ∧ codeTag (interp Z ρ γ) = tagSigma) ∨
      (h = 2 ∧ codeTag (interp Z ρ γ) = tagPath) ∨
      (h = 3 ∧ codeTag (interp Z ρ γ) = tagIPi) ∨
      (h = 4 ∧ codeTag (interp Z ρ γ) = tagUniv) := by
    intro Z h k hth hZ
    cases Z with
    | pi A B =>
      simp only [Tm.tyHead, Option.some.injEq, Prod.mk.injEq] at hth
      obtain ⟨rfl, rfl⟩ := hth
      obtain ⟨_, hpi⟩ := interp_pi_inv (TyCode_ne_empty hZ)
      exact Or.inl ⟨rfl, by rw [hpi, codeTag_piC]⟩
    | sigma A B =>
      simp only [Tm.tyHead, Option.some.injEq, Prod.mk.injEq] at hth
      obtain ⟨rfl, rfl⟩ := hth
      obtain ⟨_, hsg⟩ := interp_sigma_inv (TyCode_ne_empty hZ)
      exact Or.inr (Or.inl ⟨rfl, by rw [hsg, codeTag_sigmaC]⟩)
    | path A a b =>
      simp only [Tm.tyHead, Option.some.injEq, Prod.mk.injEq] at hth
      obtain ⟨rfl, rfl⟩ := hth
      obtain ⟨_, _, _, hpa⟩ := interp_path_inv (TyCode_ne_empty hZ)
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hpa, codeTag_pathC]⟩))
    | ipi A =>
      simp only [Tm.tyHead, Option.some.injEq, Prod.mk.injEq] at hth
      obtain ⟨rfl, rfl⟩ := hth
      obtain ⟨_, _, _, hip⟩ := interp_ipi_inv (TyCode_ne_empty hZ)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hip, codeTag_ipiC]⟩)))
    | univ l =>
      simp only [Tm.tyHead, Option.some.injEq, Prod.mk.injEq] at hth
      obtain ⟨rfl, rfl⟩ := hth
      obtain ⟨_, hun⟩ := interp_univ_inv hZ
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hun, codeTag_univC]⟩)))
    | data d ps => exact absurd rfl (TyCode_ne_empty hZ)
    | _ => simp [Tm.tyHead] at hth
  unfold Tm.headClash at hcl
  cases hXhd : X.tyHead with
  | none => simp [hXhd] at hcl
  | some p =>
    cases hYhd : Y.tyHead with
    | none => simp [hXhd, hYhd] at hcl
    | some q =>
      simp only [hXhd, hYhd, bne_iff_ne, ne_eq] at hcl
      have hY : TyCode (interp Y ρ γ) := heq ▸ hX
      obtain ⟨h1, k1⟩ := p
      obtain ⟨h2, k2⟩ := q
      have hk1 : k1 = 0 := by
        cases X <;> simp [Tm.tyHead] at hXhd
        all_goals (try exact hXhd.2.symm)
        exact absurd rfl (TyCode_ne_empty hX)
      have hk2 : k2 = 0 := by
        cases Y <;> simp [Tm.tyHead] at hYhd
        all_goals (try exact hYhd.2.symm)
        exact absurd rfl (TyCode_ne_empty hY)
      subst hk1; subst hk2
      have hne : h1 ≠ h2 := fun h => hcl (congrArg (·, 0) h)
      have ht1 := htag X h1 0 hXhd hX
      have ht2 := htag Y h2 0 hYhd hY
      have htEq : codeTag (interp X ρ γ) = codeTag (interp Y ρ γ) := congrArg codeTag heq
      rcases ht1 with ⟨rfl, c1⟩ | ⟨rfl, c1⟩ | ⟨rfl, c1⟩ | ⟨rfl, c1⟩ | ⟨rfl, c1⟩ <;>
        rcases ht2 with ⟨rfl, c2⟩ | ⟨rfl, c2⟩ | ⟨rfl, c2⟩ | ⟨rfl, c2⟩ | ⟨rfl, c2⟩
      all_goals try exact hne rfl
      all_goals
        have hnat := c1.symm.trans (htEq.trans c2)
        exact absurd (ZF.natV_inj hnat) (by decide)

/-! ## Soundness by mutual induction on derivations -/

mutual

theorem sound_wf {Ψ Φ Γ} : Wf Ψ Φ Γ → SemWf Φ Γ
  | .nil _ => by trivial
  | .cons hA => by
    have ih := sound_ty hA
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hmem, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hmem
    exact ⟨TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hmem).2,
           fun ρ' href => (hinv ρ' href).1⟩

theorem sound_ty {Ψ Φ Γ t A} : HasTy Ψ Φ Γ t A → SemTy Φ Γ t A
  | .var hΓ hl => by
    have hw := sound_wf hΓ
    refine ⟨hw, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hTy, hMem, hInv⟩ := semWf_lookup hw hρ hΦ hγ hl
    exact ⟨hTy, hMem, fun ρ' href => ⟨rfl, hInv ρ' href⟩⟩
  | .conv ht hAB => by
    have iht := sound_ty ht
    have ihAB := sound_eq hAB
    refine ⟨iht.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨_, htMem, htInv⟩ := iht.2 ρ γ hρ hΦ hγ
    obtain ⟨hU, _, hBMem, hEq, hEqInv⟩ := ihAB.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hBMem
    refine ⟨TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hBMem).2, hEq ▸ htMem,
      fun ρ' href => ⟨(htInv ρ' href).1, (hEqInv ρ' href).2.1⟩⟩
  | .restrict _ hent ht => by
    have iht := sound_ty ht
    refine ⟨semWf_restrict hent iht.1, fun ρ γ hρ hΦ' hγ =>
      iht.2 ρ γ hρ (entails_iff.1 hent ρ hρ hΦ') hγ⟩
  | @HasTy.univ _ _ _ l hl hΓ => by
    have hw := sound_wf hΓ
    have hl4 : l ≤ maxLevel := Nat.le_of_succ_le hl
    refine ⟨hw, fun ρ γ _ _ _ => ?_⟩
    simp only [interp, if_pos hl, if_pos hl4]
    exact ⟨TyCode_univC (l := l + 1) hl, WF_mem_univC (l := l + 1) hl (WF_univ (Nat.lt_succ_self l)),
      fun _ _ => ⟨trivial, trivial⟩⟩
  | @HasTy.cumul _ _ _ _ l hl hA => by
    have ih := sound_ty hA
    have hl4 : l ≤ maxLevel := Nat.le_of_succ_le hl
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hmem, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    simp only [interp, if_pos hl, if_pos hl4] at hmem ⊢
    exact ⟨TyCode_univC (l := l + 1) hl, WF_mem_univC (l := l + 1) hl (WF_mono (mem_El_univC.1 hmem).2),
      fun ρ' href => ⟨(hinv ρ' href).1, trivial⟩⟩
  | @HasTy.pi _ _ _ A B l hA hB => by
    have ihA := sound_ty hA
    have ihB := sound_ty hB
    refine ⟨ihA.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hAmem, hAinv⟩ := ihA.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAmem
    have hAWF := (mem_El_univC.1 hAmem).2
    have hATy : TyCode (interp A ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF
    have hBWF : ∀ x ∈ El (interp A ρ γ), WF l (interp B ρ (extE γ x)) := fun x hx => by
      obtain ⟨_, hBm, _⟩ := ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩
      simp only [interp, if_pos hl] at hBm
      exact (mem_El_univC.1 hBm).2
    have hpiEq : interp (.pi A B) ρ γ = piC (interp A ρ γ) (fun x => interp B ρ (extE γ x)) := by
      simp only [interp, if_pos hATy]
    refine ⟨hU, ?_, fun ρ' href => ?_⟩
    · rw [hUe, hpiEq]
      exact WF_mem_univC hl (WF_pi hAWF hBWF)
    · have hAeq := (hAinv ρ' href).1
      have hATy' : TyCode (interp A ρ' γ) := hAeq ▸ hATy
      have hpiEq' : interp (.pi A B) ρ' γ = piC (interp A ρ' γ) (fun x => interp B ρ' (extE γ x)) := by
        simp only [interp, if_pos hATy']
      refine ⟨?_, (hAinv ρ' href).2⟩
      rw [hpiEq, hpiEq', ← hAeq]
      exact piC_congr fun x hx => ((ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2 ρ' href).1
  | @HasTy.lam _ _ _ A B t _ hpi ht => by
    have ihpi := sound_ty hpi
    have iht := sound_ty ht
    refine ⟨ihpi.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hpimem, hpiinv⟩ := ihpi.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hpimem
    have hpiTy : TyCode (interp (.pi A B) ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hpimem).2
    obtain ⟨hATy, hpiEq⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
    have hlamEq : interp (.lam A t) ρ γ = lamVal (El (interp A ρ γ)) (fun x => interp t ρ (extE γ x)) := by
      simp only [interp, if_pos hATy]
    refine ⟨hpiTy, ?_, fun ρ' href => ?_⟩
    · rw [hpiEq, hlamEq, mem_El_piC]
      exact ⟨fun x => interp t ρ (extE γ x),
        fun x hx => (iht.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.1, rfl⟩
    · have hpiEqInv := (hpiinv ρ' href).1
      have hpiTy' : TyCode (interp (.pi A B) ρ' γ) := hpiEqInv ▸ hpiTy
      obtain ⟨hATy', hpiEq'⟩ := interp_pi_inv (TyCode_ne_empty hpiTy')
      have hAeq : interp A ρ γ = interp A ρ' γ :=
        (piC_inj (hpiEq.symm.trans (hpiEqInv.trans hpiEq'))).1
      have hlamEq' : interp (.lam A t) ρ' γ = lamVal (El (interp A ρ' γ)) (fun x => interp t ρ' (extE γ x)) := by
        simp only [interp, if_pos hATy']
      refine ⟨?_, hpiEqInv⟩
      rw [hlamEq, hlamEq', ← hAeq]
      exact lamVal_congr fun x hx => ((iht.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2 ρ' href).1
  | @HasTy.app _ _ _ A B f a hf ha => by
    have ihf := sound_ty hf
    have iha := sound_ty ha
    refine ⟨ihf.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hpiTy, hfmem, hfinv⟩ := ihf.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hamem, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hpiEq⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
    have hBWF := (WF_pi_inv (hpiEq ▸ hpiTy)).2
    rw [hpiEq, mem_El_piC] at hfmem
    obtain ⟨fval, hfval, hfeq⟩ := hfmem
    have hBTy : TyCode (interp (B.inst a) ρ γ) := by
      rw [interp_inst]; exact hBWF _ hamem
    refine ⟨hBTy, ?_, fun ρ' href => ?_⟩
    · rw [interp_inst]
      simp only [interp, hfeq, appVal_lamVal hamem]
      exact hfval _ hamem
    · obtain ⟨hfeqi, hpieqi⟩ := hfinv ρ' href
      obtain ⟨haeqi, _⟩ := hainv ρ' href
      have hpiTy' : TyCode (interp (.pi A B) ρ' γ) := hpieqi ▸ hpiTy
      obtain ⟨_, hpiEq'⟩ := interp_pi_inv (TyCode_ne_empty hpiTy')
      have hBeqi := (piC_inj (hpiEq.symm.trans (hpieqi.trans hpiEq'))).2 _ hamem
      refine ⟨by simp only [interp, hfeqi, haeqi], ?_⟩
      rw [interp_inst, interp_inst, ← haeqi]
      exact hBeqi
  | @HasTy.sigma _ _ _ A B l hA hB => by
    have ihA := sound_ty hA
    have ihB := sound_ty hB
    refine ⟨ihA.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hAmem, hAinv⟩ := ihA.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAmem
    have hAWF := (mem_El_univC.1 hAmem).2
    have hATy : TyCode (interp A ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF
    have hBWF : ∀ x ∈ El (interp A ρ γ), WF l (interp B ρ (extE γ x)) := fun x hx => by
      obtain ⟨_, hBm, _⟩ := ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩
      simp only [interp, if_pos hl] at hBm
      exact (mem_El_univC.1 hBm).2
    have hsgEq : interp (.sigma A B) ρ γ = sigmaC (interp A ρ γ) (fun x => interp B ρ (extE γ x)) := by
      simp only [interp, if_pos hATy]
    refine ⟨hU, ?_, fun ρ' href => ?_⟩
    · rw [hUe, hsgEq]
      exact WF_mem_univC hl (WF_sigma hAWF hBWF)
    · have hAeq := (hAinv ρ' href).1
      have hATy' : TyCode (interp A ρ' γ) := hAeq ▸ hATy
      have hsgEq' : interp (.sigma A B) ρ' γ = sigmaC (interp A ρ' γ) (fun x => interp B ρ' (extE γ x)) := by
        simp only [interp, if_pos hATy']
      refine ⟨?_, (hAinv ρ' href).2⟩
      rw [hsgEq, hsgEq', ← hAeq]
      exact sigmaC_congr fun x hx => ((ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2 ρ' href).1
  | .pair hsg ha hb => by
    have ihsg := sound_ty hsg
    have iha := sound_ty ha
    have ihb := sound_ty hb
    refine ⟨ihsg.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hsgmem, hsginv⟩ := ihsg.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hsgmem
    have hsgTy : TyCode (interp (.sigma _ _) ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hsgmem).2
    obtain ⟨_, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
    obtain ⟨_, hamem, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hbmem, hbinv⟩ := ihb.2 ρ γ hρ hΦ hγ
    rw [interp_inst] at hbmem
    refine ⟨hsgTy, ?_, fun ρ' href => ?_⟩
    · rw [hsgEq, mem_El_sigmaC]
      exact ⟨interp _ ρ γ, hamem, interp _ ρ γ, hbmem, rfl⟩
    · exact ⟨by simp only [interp, (hainv ρ' href).1, (hbinv ρ' href).1], (hsginv ρ' href).1⟩
  | .fst hp => by
    have ihp := sound_ty hp
    refine ⟨ihp.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hsgTy, hpmem, hpinv⟩ := ihp.2 ρ γ hρ hΦ hγ
    obtain ⟨hATy, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
    rw [hsgEq, mem_El_sigmaC] at hpmem
    obtain ⟨x, hx, y, _, hpeq⟩ := hpmem
    refine ⟨hATy, ?_, fun ρ' href => ?_⟩
    · simp only [interp, hpeq, fstVal_pairVal]; exact hx
    · obtain ⟨hpeqi, hsgeqi⟩ := hpinv ρ' href
      have hsgTy' : TyCode (interp (.sigma _ _) ρ' γ) := hsgeqi ▸ hsgTy
      obtain ⟨_, hsgEq'⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy')
      exact ⟨by simp only [interp, hpeqi], (sigmaC_inj (hsgEq.symm.trans (hsgeqi.trans hsgEq'))).1⟩
  | @HasTy.snd _ _ _ A B p hp => by
    have ihp := sound_ty hp
    refine ⟨ihp.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hsgTy, hpmem, hpinv⟩ := ihp.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
    have hBWF := (WF_sigma_inv (hsgEq ▸ hsgTy)).2
    rw [hsgEq, mem_El_sigmaC] at hpmem
    obtain ⟨x, hx, y, hy, hpeq⟩ := hpmem
    have hfst : interp (.fst p) ρ γ = x := by simp only [interp, hpeq, fstVal_pairVal]
    refine ⟨by rw [interp_inst, hfst]; exact hBWF x hx, ?_, fun ρ' href => ?_⟩
    · rw [interp_inst, hfst]
      simp only [interp, hpeq, sndVal_pairVal]; exact hy
    · obtain ⟨hpeqi, hsgeqi⟩ := hpinv ρ' href
      have hsgTy' : TyCode (interp (.sigma A B) ρ' γ) := hsgeqi ▸ hsgTy
      obtain ⟨_, hsgEq'⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy')
      have hBeqi := (sigmaC_inj (hsgEq.symm.trans (hsgeqi.trans hsgEq'))).2 x hx
      refine ⟨by simp only [interp, hpeqi], ?_⟩
      rw [interp_inst, interp_inst, show interp (.fst p) ρ' γ = x from by simp only [interp, ← hpeqi, hpeq, fstVal_pairVal], hfst]
      exact hBeqi
  | @HasTy.path _ _ _ A a b l hA ha hb => by
    have ihA := sound_ty hA
    have iha := sound_ty ha
    have ihb := sound_ty hb
    refine ⟨iha.1, fun ρ γ hρ hΦ hγ => ?_⟩
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    obtain ⟨hU, hAmem, hAinv⟩ := ihA.2 (extI ρ .a) γ hρa hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAmem
    have hAWF := (mem_El_univC.1 hAmem).2
    have hATy : TyCode (interp A (extI ρ .a) γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF
    have hA0 : interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .zero) (refines_extI_a hρ (by decide))).1.symm
    have hA1 : interp A (extI ρ .one) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .one) (refines_extI_a hρ (by decide))).1.symm
    obtain ⟨_, hamem, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hbmem, hbinv⟩ := ihb.2 ρ γ hρ hΦ hγ
    rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0] at hamem
    rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1] at hbmem
    have hpathEq : interp (.path A a b) ρ γ =
        pathC (interp A (extI ρ .a) γ) (interp a ρ γ) (interp b ρ γ) :=
      if_pos ⟨hA0, hA1, hATy⟩
    refine ⟨hU, ?_, fun ρ' href => ?_⟩
    · rw [show interp (.univ l) ρ γ = univC l from if_pos hl, hpathEq]
      exact WF_mem_univC hl (WF_path hAWF hamem hbmem)
    · have hAeq : interp A (extI ρ .a) γ = interp A (extI ρ' .a) γ :=
        (hAinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))).1
      have hA0' : interp A (extI ρ' .zero) γ = interp A (extI ρ' .a) γ := by
        rw [← hAeq]
        exact (hAinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
      have hA1' : interp A (extI ρ' .one) γ = interp A (extI ρ' .a) γ := by
        rw [← hAeq]
        exact (hAinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
      have hpathEq' : interp (.path A a b) ρ' γ =
          pathC (interp A (extI ρ' .a) γ) (interp a ρ' γ) (interp b ρ' γ) :=
        if_pos ⟨hA0', hA1', hAeq ▸ hATy⟩
      refine ⟨?_, (hAinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))).2⟩
      rw [hpathEq, hpathEq', hAeq, (hainv ρ' href).1, (hbinv ρ' href).1]
  | @HasTy.plam _ _ _ A a b t _ hP ht h0 h1 => by
    have ihP := sound_ty hP
    have iht := sound_ty ht
    have ih0 := sound_eq h0
    have ih1 := sound_eq h1
    refine ⟨ihP.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hPmem, hPinv⟩ := ihP.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hPmem
    have hPTy : TyCode (interp (.path A a b) ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hPmem).2
    obtain ⟨_, _, _, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    obtain ⟨_, htmem, htinv⟩ := iht.2 (extI ρ .a) γ hρa hΦa hγa
    have ht0 : interp t (extI ρ .zero) γ = interp t (extI ρ .a) γ :=
      (htinv (extI ρ .zero) (refines_extI_a hρ (by decide))).1.symm
    have ht1 : interp t (extI ρ .one) γ = interp t (extI ρ .a) γ :=
      (htinv (extI ρ .one) (refines_extI_a hρ (by decide))).1.symm
    have heq0 : interp t (extI ρ .a) γ = interp a ρ γ := by
      have h := (ih0.2 ρ γ hρ hΦ hγ).2.2.2.1
      rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, ht0] at h
      exact h
    have heq1 : interp t (extI ρ .a) γ = interp b ρ γ := by
      have h := (ih1.2 ρ γ hρ hΦ hγ).2.2.2.1
      rw [interp_dinst, show I.one.eval ρ = .one from rfl, ht1] at h
      exact h
    have hplamEq : interp (.plam t) ρ γ = interp t (extI ρ .a) γ := interp_plam_of ht0 ht1
    refine ⟨hPTy, ?_, fun ρ' href => ?_⟩
    · rw [hPEq, hplamEq, mem_El_pathC]
      exact ⟨htmem, heq0, heq1⟩
    · have hteq := (htinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))).1
      have ht0' : interp t (extI ρ' .zero) γ = interp t (extI ρ' .a) γ := by
        rw [← hteq]
        exact (htinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
      have ht1' : interp t (extI ρ' .one) γ = interp t (extI ρ' .a) γ := by
        rw [← hteq]
        exact (htinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
      have hplamEq' : interp (.plam t) ρ' γ = interp t (extI ρ' .a) γ := interp_plam_of ht0' ht1'
      exact ⟨by rw [hplamEq, hplamEq', hteq], (hPinv ρ' href).1⟩
  | @HasTy.papp _ _ _ A a b p r hp _ => by
    have ihp := sound_ty hp
    refine ⟨ihp.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hpmem, hpinv⟩ := ihp.2 ρ γ hρ hΦ hγ
    obtain ⟨hA0, hA1, hATy, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    rw [hPEq, mem_El_pathC] at hpmem
    have hAr : interp (A.dinst r) ρ γ = interp A (extI ρ .a) γ := const_line_dinst hρ hA0 hA1
    refine ⟨hAr ▸ hATy, by simp only [interp, hAr]; exact hpmem.1, fun ρ' href => ?_⟩
    obtain ⟨hpeqi, hPeqi⟩ := hpinv ρ' href
    have hPTy' : TyCode (interp (.path A a b) ρ' γ) := hPeqi ▸ hPTy
    obtain ⟨hA0', hA1', _, hPEq'⟩ := interp_path_inv (TyCode_ne_empty hPTy')
    have hAr' : interp (A.dinst r) ρ' γ = interp A (extI ρ' .a) γ := const_line_dinst href.2.1 hA0' hA1'
    exact ⟨hpeqi, by rw [hAr, hAr']; exact (pathC_inj (hPEq.symm.trans (hPeqi.trans hPEq'))).1⟩
  | @HasTy.ipi _ _ _ A l hΓ hA => by
    have hw := sound_wf hΓ
    have ihA := sound_ty hA
    refine ⟨hw, fun ρ γ hρ hΦ hγ => ?_⟩
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    obtain ⟨hU, hAmem, hAinv⟩ := ihA.2 (extI ρ .a) γ hρa hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAmem
    have hAWF := (mem_El_univC.1 hAmem).2
    have hATy : TyCode (interp A (extI ρ .a) γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF
    have hA0 : interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .zero) (refines_extI_a hρ (by decide))).1.symm
    have hA1 : interp A (extI ρ .one) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .one) (refines_extI_a hρ (by decide))).1.symm
    have hipiEq : interp (.ipi A) ρ γ = ipiC (interp A (extI ρ .a) γ) :=
      if_pos ⟨hA0, hA1, hATy⟩
    refine ⟨hU, ?_, fun ρ' href => ?_⟩
    · rw [show interp (.univ l) ρ γ = univC l from if_pos hl, hipiEq]; exact WF_mem_univC hl (WF_ipi hAWF)
    · have hAeq := (hAinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))).1
      have hA0' : interp A (extI ρ' .zero) γ = interp A (extI ρ' .a) γ := by
        rw [← hAeq]
        exact (hAinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
      have hA1' : interp A (extI ρ' .one) γ = interp A (extI ρ' .a) γ := by
        rw [← hAeq]
        exact (hAinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
      have hipiEq' : interp (.ipi A) ρ' γ = ipiC (interp A (extI ρ' .a) γ) :=
        if_pos ⟨hA0', hA1', hAeq ▸ hATy⟩
      exact ⟨by rw [hipiEq, hipiEq', hAeq],
        (hAinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))).2⟩
  | @HasTy.ilam _ _ _ A t _ hI ht => by
    have ihI := sound_ty hI
    have iht := sound_ty ht
    refine ⟨ihI.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hImem, hIinv⟩ := ihI.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hImem
    have hITy : TyCode (interp (.ipi A) ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hImem).2
    obtain ⟨_, _, _, hIEq⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    obtain ⟨_, htmem, htinv⟩ := iht.2 (extI ρ .a) γ hρa hΦa hγa
    have ht0 : interp t (extI ρ .zero) γ = interp t (extI ρ .a) γ :=
      (htinv (extI ρ .zero) (refines_extI_a hρ (by decide))).1.symm
    have ht1 : interp t (extI ρ .one) γ = interp t (extI ρ .a) γ :=
      (htinv (extI ρ .one) (refines_extI_a hρ (by decide))).1.symm
    have hplamEq : interp (.plam t) ρ γ = interp t (extI ρ .a) γ := interp_plam_of ht0 ht1
    refine ⟨hITy, by rw [hIEq, El_ipiC, hplamEq]; exact htmem, fun ρ' href => ?_⟩
    have hteq := (htinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))).1
    have ht0' : interp t (extI ρ' .zero) γ = interp t (extI ρ' .a) γ := by
      rw [← hteq]
      exact (htinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have ht1' : interp t (extI ρ' .one) γ = interp t (extI ρ' .a) γ := by
      rw [← hteq]
      exact (htinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have hplamEq' : interp (.plam t) ρ' γ = interp t (extI ρ' .a) γ := interp_plam_of ht0' ht1'
    exact ⟨by rw [hplamEq, hplamEq', hteq], (hIinv ρ' href).1⟩
  | @HasTy.iapp _ _ _ A p r hp _ => by
    have ihp := sound_ty hp
    refine ⟨ihp.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hITy, hpmem, hpinv⟩ := ihp.2 ρ γ hρ hΦ hγ
    obtain ⟨hA0, hA1, hATy, hIEq⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
    rw [hIEq, El_ipiC] at hpmem
    have hAr : interp (A.dinst r) ρ γ = interp A (extI ρ .a) γ := const_line_dinst hρ hA0 hA1
    refine ⟨hAr ▸ hATy, by simp only [interp, hAr]; exact hpmem, fun ρ' href => ?_⟩
    obtain ⟨hpeqi, hIeqi⟩ := hpinv ρ' href
    have hITy' : TyCode (interp (.ipi A) ρ' γ) := hIeqi ▸ hITy
    obtain ⟨hA0', hA1', _, hIEq'⟩ := interp_ipi_inv (TyCode_ne_empty hITy')
    have hAr' : interp (A.dinst r) ρ' γ = interp A (extI ρ' .a) γ := const_line_dinst href.2.1 hA0' hA1'
    exact ⟨hpeqi, by rw [hAr, hAr']; exact ipiC_inj (hIEq.symm.trans (hIeqi.trans hIEq'))⟩
  | @HasTy.split _ _ _ A φ ψ t u _ _ _ hor hA ht hu htu => by
    have ihA := sound_ty hA
    have iht := sound_ty ht
    have ihu := sound_ty hu
    have ihtu := sound_eq htu
    refine ⟨ihA.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hAmem, hAinv⟩ := ihA.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAmem
    have hATy : TyCode (interp A ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hAmem).2
    have hevalSplit : ∀ ρ₁, K3Asg ρ₁ → Φ.eval ρ₁ = .one → EnvOK ρ₁ Γ γ →
        (φ.eval ρ₁ = .one → interp (.split φ t ψ u) ρ₁ γ = interp t ρ₁ γ) ∧
        (ψ.eval ρ₁ = .one → interp (.split φ t ψ u) ρ₁ γ = interp u ρ₁ γ) := by
      intro ρ₁ hρ₁ hΦ₁ hγ₁
      constructor
      · intro hφ₁
        refine interp_split_of (Or.inl hφ₁) (fun _ => rfl) (fun hψ₁ => ?_)
        have hΦφψ : (cof (cof Φ φ) ψ).eval ρ₁ = .one :=
          meet_one_iff.2 ⟨meet_one_iff.2 ⟨hΦ₁, hφ₁⟩, hψ₁⟩
        exact (ihtu.2 ρ₁ γ hρ₁ hΦφψ hγ₁).2.2.2.1.symm
      · intro hψ₁
        refine interp_split_of (Or.inr hψ₁) (fun hφ₁ => ?_) (fun _ => rfl)
        have hΦφψ : (cof (cof Φ φ) ψ).eval ρ₁ = .one :=
          meet_one_iff.2 ⟨meet_one_iff.2 ⟨hΦ₁, hφ₁⟩, hψ₁⟩
        exact (ihtu.2 ρ₁ γ hρ₁ hΦφψ hγ₁).2.2.2.1
    have hcases : φ.eval ρ = .one ∨ ψ.eval ρ = .one :=
      (join_one_iff_k3 (eval_k3 hρ φ) (eval_k3 hρ ψ)).1 (entails_iff.1 hor ρ hρ hΦ)
    refine ⟨hATy, ?_, fun ρ' href => ?_⟩
    · rcases hcases with hφ | hψ
      · rw [(hevalSplit ρ hρ hΦ hγ).1 hφ]
        exact (iht.2 ρ γ hρ (meet_one_iff.2 ⟨hΦ, hφ⟩) hγ).2.1
      · rw [(hevalSplit ρ hρ hΦ hγ).2 hψ]
        exact (ihu.2 ρ γ hρ (meet_one_iff.2 ⟨hΦ, hψ⟩) hγ).2.1
    · have hΦ' := href.eval_one hΦ
      have hγ' := semWf_env_refines ihA.1 hΦ hγ href
      refine ⟨?_, (hAinv ρ' href).1⟩
      rcases hcases with hφ | hψ
      · have hφ' := href.eval_one hφ
        rw [(hevalSplit ρ hρ hΦ hγ).1 hφ, (hevalSplit ρ' href.2.1 hΦ' hγ').1 hφ']
        exact ((iht.2 ρ γ hρ (meet_one_iff.2 ⟨hΦ, hφ⟩) hγ).2.2 ρ' href).1
      · have hψ' := href.eval_one hψ
        rw [(hevalSplit ρ hρ hΦ hγ).2 hψ, (hevalSplit ρ' href.2.1 hΦ' hγ').2 hψ']
        exact ((ihu.2 ρ γ hρ (meet_one_iff.2 ⟨hΦ, hψ⟩) hγ).2.2 ρ' href).1
  | .abort hzero hA => by
    have ihA := sound_ty hA
    refine ⟨ihA.1, fun ρ _ hρ hΦ _ => ?_⟩
    have := entails_iff.1 hzero ρ hρ hΦ
    cases this
  | @HasTy.transp _ _ _ A φ a _ hA _ _ ha => by
    have ihA := sound_ty hA
    have iha := sound_ty ha
    refine ⟨iha.1, fun ρ γ hρ hΦ hγ => ?_⟩
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    obtain ⟨hU, hAmem, hAinv⟩ := ihA.2 (extI ρ .a) γ hρa hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAmem
    have hATy : TyCode (interp A (extI ρ .a) γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hAmem).2
    have hA0 : interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .zero) (refines_extI_a hρ (by decide))).1.symm
    have hA1 : interp A (extI ρ .one) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .one) (refines_extI_a hρ (by decide))).1.symm
    obtain ⟨_, hamem, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0] at hamem
    have htrEq : interp (.transp A φ a) ρ γ = interp a ρ γ := interp_transp_of hA0 hA1 hATy hamem
    have hAd1 : interp (A.dinst .one) ρ γ = interp A (extI ρ .a) γ := by
      rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
    refine ⟨hAd1 ▸ hATy, by rw [htrEq, hAd1]; exact hamem, fun ρ' href => ?_⟩
    have hAeq := (hAinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))).1
    have hA0' : interp A (extI ρ' .zero) γ = interp A (extI ρ' .a) γ := by
      rw [← hAeq]
      exact (hAinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have hA1' : interp A (extI ρ' .one) γ = interp A (extI ρ' .a) γ := by
      rw [← hAeq]
      exact (hAinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have haeq := (hainv ρ' href).1
    have htrEq' : interp (.transp A φ a) ρ' γ = interp a ρ' γ :=
      interp_transp_of hA0' hA1' (hAeq ▸ hATy) (hAeq ▸ haeq ▸ hamem)
    have hAd1' : interp (A.dinst .one) ρ' γ = interp A (extI ρ' .a) γ := by
      rw [interp_dinst, show I.one.eval ρ' = .one from rfl, hA1']
    exact ⟨by rw [htrEq, htrEq', haeq], by rw [hAd1, hAd1', hAeq]⟩
  | @HasTy.hcomp _ _ _ A φ u a _ hA _ hu ha hu0 => by
    have ihA := sound_ty hA
    have ihu := sound_ty hu
    have iha := sound_ty ha
    have ihu0 := sound_eq hu0
    refine ⟨ihA.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hAmem, hAinv⟩ := ihA.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAmem
    have hATy : TyCode (interp A ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hAmem).2
    obtain ⟨_, hamem, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    have htube : ∀ ρ₁, K3Asg ρ₁ → Φ.eval ρ₁ = .one → EnvOK ρ₁ Γ γ → φ.eval ρ₁ = .one →
        interp u (extI ρ₁ .zero) γ = interp a ρ₁ γ ∧
        interp u (extI ρ₁ .a) γ = interp a ρ₁ γ ∧
        interp u (extI ρ₁ .one) γ = interp a ρ₁ γ := by
      intro ρ₁ hρ₁ hΦ₁ hγ₁ hφ₁
      have hΦφ₁ : (cof Φ φ).eval ρ₁ = .one := meet_one_iff.2 ⟨hΦ₁, hφ₁⟩
      have hρ₁a : K3Asg (extI ρ₁ .a) := k3Asg_extI hρ₁ (by decide)
      have hΦφa : (cof Φ φ).shift.eval (extI ρ₁ .a) = .one := by rw [eval_shift_extI]; exact hΦφ₁
      have hγ₁a : EnvOK (extI ρ₁ .a) Γ.dshift γ := (envOK_dshift ρ₁ .a Γ γ).2 hγ₁
      have huinv := (ihu.2 (extI ρ₁ .a) γ hρ₁a hΦφa hγ₁a).2.2
      have h0eq : interp u (extI ρ₁ .zero) γ = interp u (extI ρ₁ .a) γ :=
        (huinv (extI ρ₁ .zero) (refines_extI_a hρ₁ (by decide))).1.symm
      have h1eq : interp u (extI ρ₁ .one) γ = interp u (extI ρ₁ .a) γ :=
        (huinv (extI ρ₁ .one) (refines_extI_a hρ₁ (by decide))).1.symm
      have hz := (ihu0.2 ρ₁ γ hρ₁ hΦφ₁ hγ₁).2.2.2.1
      rw [interp_dinst, show I.zero.eval ρ₁ = .zero from rfl] at hz
      exact ⟨hz, h0eq.symm.trans hz, h1eq.trans (h0eq.symm.trans hz)⟩
    have hhcEq : interp (.hcomp A φ u a) ρ γ = interp a ρ γ :=
      interp_hcomp_of hATy hamem (htube ρ hρ hΦ hγ)
    refine ⟨hATy, hhcEq.symm ▸ hamem, fun ρ' href => ?_⟩
    have hΦ' := href.eval_one hΦ
    have hγ' := semWf_env_refines ihA.1 hΦ hγ href
    have hAeq := (hAinv ρ' href).1
    have haeq := (hainv ρ' href).1
    have hhcEq' : interp (.hcomp A φ u a) ρ' γ = interp a ρ' γ :=
      interp_hcomp_of (hAeq ▸ hATy) (hAeq ▸ haeq ▸ hamem) (htube ρ' href.2.1 hΦ' hγ')
    exact ⟨by rw [hhcEq, hhcEq', haeq], hAeq⟩

theorem sound_eq {Ψ Φ Γ t u A} : EqTm Ψ Φ Γ t u A → SemEq Φ Γ t u A
  | .refl ht => by
    have iht := sound_ty ht
    refine ⟨iht.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, hmem, hinv⟩ := iht.2 ρ γ hρ hΦ hγ
    exact ⟨hA, hmem, hmem, rfl, fun ρ' href => ⟨(hinv ρ' href).1, (hinv ρ' href).1, (hinv ρ' href).2⟩⟩
  | .symm htu => by
    have ih := sound_eq htu
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    exact ⟨hA, hm2, hm1, heq.symm, fun ρ' href =>
      ⟨(hinv ρ' href).2.1, (hinv ρ' href).1, (hinv ρ' href).2.2⟩⟩
  | .trans htu huv => by
    have ih1 := sound_eq htu
    have ih2 := sound_eq huv
    refine ⟨ih1.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, hm1, _, heq1, hinv1⟩ := ih1.2 ρ γ hρ hΦ hγ
    obtain ⟨_, _, hm3, heq2, hinv2⟩ := ih2.2 ρ γ hρ hΦ hγ
    exact ⟨hA, hm1, hm3, heq1.trans heq2, fun ρ' href =>
      ⟨(hinv1 ρ' href).1, (hinv2 ρ' href).2.1, (hinv1 ρ' href).2.2⟩⟩
  | .conv htu hAB => by
    have ih1 := sound_eq htu
    have ih2 := sound_eq hAB
    refine ⟨ih1.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hm1, hm2, heq, hinv1⟩ := ih1.2 ρ γ hρ hΦ hγ
    obtain ⟨hU, _, hBm, hABeq, hinv2⟩ := ih2.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hBm
    exact ⟨TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hBm).2,
      hABeq ▸ hm1, hABeq ▸ hm2, heq, fun ρ' href =>
        ⟨(hinv1 ρ' href).1, (hinv1 ρ' href).2.1, (hinv2 ρ' href).2.1⟩⟩
  | .restrict _ hent htu => by
    have ih := sound_eq htu
    exact ⟨semWf_restrict hent ih.1, fun ρ γ hρ hΦ' hγ =>
      ih.2 ρ γ hρ (entails_iff.1 hent ρ hρ hΦ') hγ⟩
  | @EqTm.cumul _ _ _ _ _ l hl hAB => by
    have ih := sound_eq hAB
    have hl4 : l ≤ maxLevel := Nat.le_of_succ_le hl
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    simp only [interp, if_pos hl, if_pos hl4] at hm1 hm2 ⊢
    exact ⟨TyCode_univC (l := l + 1) hl,
      WF_mem_univC (l := l + 1) hl (WF_mono (mem_El_univC.1 hm1).2),
      WF_mem_univC (l := l + 1) hl (WF_mono (mem_El_univC.1 hm2).2),
      heq, fun ρ' href => ⟨(hinv ρ' href).1, (hinv ρ' href).2.1, trivial⟩⟩
  | .absurd hzero ht _ => by
    have iht := sound_ty ht
    refine ⟨iht.1, fun ρ _ hρ hΦ _ => ?_⟩
    have := entails_iff.1 hzero ρ hρ hΦ
    cases this
  | @EqTm.«local» _ _ _ φ ψ t u _ _ _ hor ht hu h1 h2 => by
    have iht := sound_ty ht
    have ihu := sound_ty hu
    have ih1 := sound_eq h1
    have ih2 := sound_eq h2
    refine ⟨iht.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, htm, htinv⟩ := iht.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hum, huinv⟩ := ihu.2 ρ γ hρ hΦ hγ
    have heq : interp t ρ γ = interp u ρ γ := by
      rcases (join_one_iff_k3 (eval_k3 hρ φ) (eval_k3 hρ ψ)).1 (entails_iff.1 hor ρ hρ hΦ) with hφ | hψ
      · exact (ih1.2 ρ γ hρ (meet_one_iff.2 ⟨hΦ, hφ⟩) hγ).2.2.2.1
      · exact (ih2.2 ρ γ hρ (meet_one_iff.2 ⟨hΦ, hψ⟩) hγ).2.2.2.1
    exact ⟨hA, htm, hum, heq, fun ρ' href =>
      ⟨(htinv ρ' href).1, (huinv ρ' href).1, (htinv ρ' href).2⟩⟩
  | @EqTm.face _ _ _ t _ i d _ _ hlit _ ht => by
    have iht := sound_ty ht
    refine semEq_of_eq_left iht fun ρ γ hρ hΦ _ => ?_
    have h := entails_iff.1 hlit ρ hρ hΦ
    have hρi : ρ i = (I.ofDir d).eval ρ := by
      cases d with
      | true => exact h
      | false => exact neg_one_iff.1 h
    exact (interp_dset_eq t γ hρi).symm
  | @EqTm.faceU _ _ _ t i d _ _ hlit ht => by
    have iht := sound_ty ht
    refine semEq_of_eq_left iht fun ρ γ hρ hΦ _ => ?_
    have h := entails_iff.1 hlit ρ hρ hΦ
    have hρi : ρ i = (I.ofDir d).eval ρ := by
      cases d with
      | true => exact h
      | false => exact neg_one_iff.1 h
    exact (interp_dset_eq t γ hρi).symm
  | @EqTm.pi _ _ _ A A' B B' l hAA hBB => by
    have ihA := sound_eq hAA
    have ihB := sound_eq hBB
    refine ⟨ihA.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hAm, hAm', hAeq, hAinv⟩ := ihA.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAm hAm'
    have hAWF := (mem_El_univC.1 hAm).2
    have hAWF' := (mem_El_univC.1 hAm').2
    have hATy : TyCode (interp A ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF
    have hATy' : TyCode (interp A' ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF'
    have hBWF : ∀ x ∈ El (interp A ρ γ), WF l (interp B ρ (extE γ x)) := fun x hx => by
      have hm := (ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.1
      simp only [interp, if_pos hl] at hm; exact (mem_El_univC.1 hm).2
    have hBWF' : ∀ x ∈ El (interp A' ρ γ), WF l (interp B' ρ (extE γ x)) := fun x hx => by
      have hm := (ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.1
      simp only [interp, if_pos hl] at hm; exact (mem_El_univC.1 hm).2
    have hBeq : ∀ x ∈ El (interp A ρ γ), interp B ρ (extE γ x) = interp B' ρ (extE γ x) := fun x hx =>
      (ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2.2.1
    have hpiEq : interp (.pi A B) ρ γ = piC (interp A ρ γ) (fun x => interp B ρ (extE γ x)) := by
      simp only [interp, if_pos hATy]
    have hpiEq' : interp (.pi A' B') ρ γ = piC (interp A' ρ γ) (fun x => interp B' ρ (extE γ x)) := by
      simp only [interp, if_pos hATy']
    have hEq : interp (.pi A B) ρ γ = interp (.pi A' B') ρ γ := by
      rw [hpiEq, hpiEq', ← hAeq]; exact piC_congr hBeq
    refine ⟨hU, by rw [hUe, hpiEq]; exact WF_mem_univC hl (WF_pi hAWF hBWF),
      by rw [hUe, hpiEq']; exact WF_mem_univC hl (WF_pi hAWF' hBWF'), hEq, fun ρ' href => ?_⟩
    obtain ⟨hAi, hAi', hUi⟩ := hAinv ρ' href
    have hpi1 : interp (.pi A B) ρ' γ = piC (interp A ρ' γ) (fun x => interp B ρ' (extE γ x)) := by
      simp only [interp, if_pos (hAi ▸ hATy)]
    have hpi2 : interp (.pi A' B') ρ' γ = piC (interp A' ρ' γ) (fun x => interp B' ρ' (extE γ x)) := by
      simp only [interp, if_pos (hAi' ▸ hATy')]
    refine ⟨?_, ?_, hUi⟩
    · rw [hpiEq, hpi1, ← hAi]
      exact piC_congr fun x hx => ((ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2.2.2 ρ' href).1
    · rw [hpiEq', hpi2, ← hAi']
      exact piC_congr fun x hx => ((ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.2.2 ρ' href).2.1
  | @EqTm.lam _ _ _ A B t t' _ hpi htt => by
    have ihpi := sound_ty hpi
    have iht := sound_eq htt
    refine ⟨ihpi.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hpim, hpiinv⟩ := ihpi.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hpim
    have hpiTy : TyCode (interp (.pi A B) ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hpim).2
    obtain ⟨hATy, hpiEq⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
    have hl1 : interp (.lam A t) ρ γ = lamVal (El (interp A ρ γ)) (fun x => interp t ρ (extE γ x)) :=
      if_pos hATy
    have hl2 : interp (.lam A t') ρ γ = lamVal (El (interp A ρ γ)) (fun x => interp t' ρ (extE γ x)) :=
      if_pos hATy
    refine ⟨hpiTy,
      by rw [hpiEq, hl1, mem_El_piC]; exact ⟨_, fun x hx => (iht.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.1, rfl⟩,
      by rw [hpiEq, hl2, mem_El_piC]; exact ⟨_, fun x hx => (iht.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2.1, rfl⟩,
      by rw [hl1, hl2]; exact lamVal_congr fun x hx => (iht.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2.2.1,
      fun ρ' href => ?_⟩
    have hpieqi := (hpiinv ρ' href).1
    have hpiTy' : TyCode (interp (.pi A B) ρ' γ) := hpieqi ▸ hpiTy
    obtain ⟨hATy', hpiEq'⟩ := interp_pi_inv (TyCode_ne_empty hpiTy')
    have hAeq := (piC_inj (hpiEq.symm.trans (hpieqi.trans hpiEq'))).1
    have hl1' : interp (.lam A t) ρ' γ = lamVal (El (interp A ρ' γ)) (fun x => interp t ρ' (extE γ x)) :=
      if_pos hATy'
    have hl2' : interp (.lam A t') ρ' γ = lamVal (El (interp A ρ' γ)) (fun x => interp t' ρ' (extE γ x)) :=
      if_pos hATy'
    exact ⟨by rw [hl1, hl1', ← hAeq]; exact lamVal_congr fun x hx => ((iht.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2.2.2 ρ' href).1,
      by rw [hl2, hl2', ← hAeq]; exact lamVal_congr fun x hx => ((iht.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2.2.2 ρ' href).2.1,
      hpieqi⟩
  | @EqTm.app _ _ _ A B f f' a a' hff haa => by
    have ihf := sound_eq hff
    have iha := sound_eq haa
    refine ⟨ihf.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hpiTy, hfm, hfm', hfeq, hfinv⟩ := ihf.2 ρ γ hρ hΦ hγ
    obtain ⟨_, ham, ham', haeq, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hpiEq⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
    have hBWF := (WF_pi_inv (hpiEq ▸ hpiTy)).2
    rw [hpiEq, mem_El_piC] at hfm hfm'
    obtain ⟨fv, hfv, hfvEq⟩ := hfm
    obtain ⟨fv', hfv', hfvEq'⟩ := hfm'
    have hBTy : TyCode (interp (B.inst a) ρ γ) := by rw [interp_inst]; exact hBWF _ ham
    refine ⟨hBTy,
      by rw [interp_inst]; simp only [interp, hfvEq, appVal_lamVal ham]; exact hfv _ ham,
      by rw [interp_inst, haeq]; simp only [interp, hfvEq', appVal_lamVal ham']; exact hfv' _ ham',
      by simp only [interp, hfeq, haeq],
      fun ρ' href => ?_⟩
    obtain ⟨hfi, hfi', hpii⟩ := hfinv ρ' href
    obtain ⟨hai, hai', _⟩ := hainv ρ' href
    have hpiTy' : TyCode (interp (.pi A B) ρ' γ) := hpii ▸ hpiTy
    obtain ⟨_, hpiEq'⟩ := interp_pi_inv (TyCode_ne_empty hpiTy')
    have hBeqi := (piC_inj (hpiEq.symm.trans (hpii.trans hpiEq'))).2 _ ham
    exact ⟨by simp only [interp, hfi, hai], by simp only [interp, hfi', hai'],
      by rw [interp_inst, interp_inst, ← hai]; exact hBeqi⟩
  | @EqTm.sigma _ _ _ A A' B B' l hAA hBB => by
    have ihA := sound_eq hAA
    have ihB := sound_eq hBB
    refine ⟨ihA.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hAm, hAm', hAeq, hAinv⟩ := ihA.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAm hAm'
    have hAWF := (mem_El_univC.1 hAm).2
    have hAWF' := (mem_El_univC.1 hAm').2
    have hATy : TyCode (interp A ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF
    have hATy' : TyCode (interp A' ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF'
    have hBWF : ∀ x ∈ El (interp A ρ γ), WF l (interp B ρ (extE γ x)) := fun x hx => by
      have hm := (ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.1
      simp only [interp, if_pos hl] at hm; exact (mem_El_univC.1 hm).2
    have hBWF' : ∀ x ∈ El (interp A' ρ γ), WF l (interp B' ρ (extE γ x)) := fun x hx => by
      have hm := (ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.1
      simp only [interp, if_pos hl] at hm; exact (mem_El_univC.1 hm).2
    have hBeq : ∀ x ∈ El (interp A ρ γ), interp B ρ (extE γ x) = interp B' ρ (extE γ x) := fun x hx =>
      (ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2.2.1
    have hsgEq : interp (.sigma A B) ρ γ = sigmaC (interp A ρ γ) (fun x => interp B ρ (extE γ x)) := by
      simp only [interp, if_pos hATy]
    have hsgEq' : interp (.sigma A' B') ρ γ = sigmaC (interp A' ρ γ) (fun x => interp B' ρ (extE γ x)) := by
      simp only [interp, if_pos hATy']
    have hEq : interp (.sigma A B) ρ γ = interp (.sigma A' B') ρ γ := by
      rw [hsgEq, hsgEq', ← hAeq]; exact sigmaC_congr hBeq
    refine ⟨hU, by rw [hUe, hsgEq]; exact WF_mem_univC hl (WF_sigma hAWF hBWF),
      by rw [hUe, hsgEq']; exact WF_mem_univC hl (WF_sigma hAWF' hBWF'), hEq, fun ρ' href => ?_⟩
    obtain ⟨hAi, hAi', hUi⟩ := hAinv ρ' href
    have hsg1 : interp (.sigma A B) ρ' γ = sigmaC (interp A ρ' γ) (fun x => interp B ρ' (extE γ x)) := by
      simp only [interp, if_pos (hAi ▸ hATy)]
    have hsg2 : interp (.sigma A' B') ρ' γ = sigmaC (interp A' ρ' γ) (fun x => interp B' ρ' (extE γ x)) := by
      simp only [interp, if_pos (hAi' ▸ hATy')]
    refine ⟨?_, ?_, hUi⟩
    · rw [hsgEq, hsg1, ← hAi]
      exact sigmaC_congr fun x hx => ((ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hx⟩).2.2.2.2 ρ' href).1
    · rw [hsgEq', hsg2, ← hAi']
      exact sigmaC_congr fun x hx => ((ihB.2 ρ (extE γ x) hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.2.2 ρ' href).2.1
  | .pair hsg haa hbb => by
    have ihsg := sound_ty hsg
    have iha := sound_eq haa
    have ihb := sound_eq hbb
    refine ⟨ihsg.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hsgm, hsginv⟩ := ihsg.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hsgm
    have hsgTy : TyCode (interp (.sigma _ _) ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hsgm).2
    obtain ⟨_, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
    obtain ⟨_, ham, ham', haeq, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hbm, hbm', hbeq, hbinv⟩ := ihb.2 ρ γ hρ hΦ hγ
    rw [interp_inst] at hbm hbm'
    refine ⟨hsgTy,
      by rw [hsgEq, mem_El_sigmaC]; exact ⟨_, ham, _, hbm, rfl⟩,
      by rw [hsgEq, mem_El_sigmaC]; exact ⟨_, ham', _, haeq ▸ hbm', rfl⟩,
      by simp only [interp, haeq, hbeq],
      fun ρ' href => ⟨by simp only [interp, (hainv ρ' href).1, (hbinv ρ' href).1],
        by simp only [interp, (hainv ρ' href).2.1, (hbinv ρ' href).2.1], (hsginv ρ' href).1⟩⟩
  | .fst hpp => by
    have ihp := sound_eq hpp
    refine ⟨ihp.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hsgTy, hpm, hpm', hpeq, hpinv⟩ := ihp.2 ρ γ hρ hΦ hγ
    obtain ⟨hATy, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
    rw [hsgEq, mem_El_sigmaC] at hpm hpm'
    obtain ⟨x, hx, _, _, hpx⟩ := hpm
    obtain ⟨x', hx', _, _, hpx'⟩ := hpm'
    refine ⟨hATy, by simp only [interp, hpx, fstVal_pairVal]; exact hx,
      by simp only [interp, hpx', fstVal_pairVal]; exact hx',
      by simp only [interp, hpeq], fun ρ' href => ?_⟩
    obtain ⟨hpi, hpi', hsgi⟩ := hpinv ρ' href
    have hsgTy' : TyCode (interp (.sigma _ _) ρ' γ) := hsgi ▸ hsgTy
    obtain ⟨_, hsgEq'⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy')
    exact ⟨by simp only [interp, hpi], by simp only [interp, hpi'],
      (sigmaC_inj (hsgEq.symm.trans (hsgi.trans hsgEq'))).1⟩
  | @EqTm.snd _ _ _ A B p p' hpp => by
    have ihp := sound_eq hpp
    refine ⟨ihp.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hsgTy, hpm, hpm', hpeq, hpinv⟩ := ihp.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
    have hBWF := (WF_sigma_inv (hsgEq ▸ hsgTy)).2
    rw [hsgEq, mem_El_sigmaC] at hpm hpm'
    obtain ⟨x, hx, y, hy, hpx⟩ := hpm
    have hfst : interp (.fst p) ρ γ = x := by simp only [interp, hpx, fstVal_pairVal]
    refine ⟨by rw [interp_inst, hfst]; exact hBWF x hx,
      by rw [interp_inst, hfst]; simp only [interp, hpx, sndVal_pairVal]; exact hy,
      by rw [interp_inst, hfst]; simp only [interp, ← hpeq, hpx, sndVal_pairVal]; exact hy,
      by simp only [interp, hpeq], fun ρ' href => ?_⟩
    obtain ⟨hpi, hpi', hsgi⟩ := hpinv ρ' href
    have hsgTy' : TyCode (interp (.sigma A B) ρ' γ) := hsgi ▸ hsgTy
    obtain ⟨_, hsgEq'⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy')
    have hBeqi := (sigmaC_inj (hsgEq.symm.trans (hsgi.trans hsgEq'))).2 x hx
    exact ⟨by simp only [interp, hpi], by simp only [interp, hpi'],
      by rw [interp_inst, interp_inst, show interp (.fst p) ρ' γ = x from by simp only [interp, ← hpi, hpx, fstVal_pairVal], hfst]; exact hBeqi⟩
  | @EqTm.path _ _ _ A A' a a' b b' _ hAA haa hbb => by
    have ihA := sound_eq hAA
    have iha := sound_eq haa
    have ihb := sound_eq hbb
    refine ⟨iha.1, fun ρ γ hρ hΦ hγ => ?_⟩
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    obtain ⟨hU, hAm, hAm', hAeq, hAinv⟩ := ihA.2 (extI ρ .a) γ hρa hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAm hAm'
    have hAWF := (mem_El_univC.1 hAm).2
    have hAWF' := (mem_El_univC.1 hAm').2
    have hATy : TyCode (interp A (extI ρ .a) γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF
    have hATy' : TyCode (interp A' (extI ρ .a) γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF'
    have hA0 : interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .zero) (refines_extI_a hρ (by decide))).1.symm
    have hA1 : interp A (extI ρ .one) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .one) (refines_extI_a hρ (by decide))).1.symm
    have hA0' : interp A' (extI ρ .zero) γ = interp A' (extI ρ .a) γ :=
      (hAinv (extI ρ .zero) (refines_extI_a hρ (by decide))).2.1.symm
    have hA1' : interp A' (extI ρ .one) γ = interp A' (extI ρ .a) γ :=
      (hAinv (extI ρ .one) (refines_extI_a hρ (by decide))).2.1.symm
    obtain ⟨_, ham, ham', haeq, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hbm, hbm', hbeq, hbinv⟩ := ihb.2 ρ γ hρ hΦ hγ
    rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0] at ham ham'
    rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1] at hbm hbm'
    have hp1 : interp (.path A a b) ρ γ = pathC (interp A (extI ρ .a) γ) (interp a ρ γ) (interp b ρ γ) :=
      if_pos ⟨hA0, hA1, hATy⟩
    have hp2 : interp (.path A' a' b') ρ γ = pathC (interp A' (extI ρ .a) γ) (interp a' ρ γ) (interp b' ρ γ) :=
      if_pos ⟨hA0', hA1', hATy'⟩
    refine ⟨hU,
      by rw [show interp (.univ _) ρ γ = univC _ from if_pos hl, hp1]; exact WF_mem_univC hl (WF_path hAWF ham hbm),
      by rw [show interp (.univ _) ρ γ = univC _ from if_pos hl, hp2]; exact WF_mem_univC hl (WF_path hAWF' (hAeq ▸ ham') (hAeq ▸ hbm')),
      by rw [hp1, hp2, hAeq, haeq, hbeq], fun ρ' href => ?_⟩
    obtain ⟨hAi, hAi', hUi⟩ := hAinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))
    have hA0r : interp A (extI ρ' .zero) γ = interp A (extI ρ' .a) γ := by
      rw [← hAi]; exact (hAinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have hA1r : interp A (extI ρ' .one) γ = interp A (extI ρ' .a) γ := by
      rw [← hAi]; exact (hAinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have hA0r' : interp A' (extI ρ' .zero) γ = interp A' (extI ρ' .a) γ := by
      rw [← hAi']; exact (hAinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).2.1.symm
    have hA1r' : interp A' (extI ρ' .one) γ = interp A' (extI ρ' .a) γ := by
      rw [← hAi']; exact (hAinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).2.1.symm
    have hp1' : interp (.path A a b) ρ' γ = pathC (interp A (extI ρ' .a) γ) (interp a ρ' γ) (interp b ρ' γ) :=
      if_pos ⟨hA0r, hA1r, hAi ▸ hATy⟩
    have hp2' : interp (.path A' a' b') ρ' γ = pathC (interp A' (extI ρ' .a) γ) (interp a' ρ' γ) (interp b' ρ' γ) :=
      if_pos ⟨hA0r', hA1r', hAi' ▸ hATy'⟩
    exact ⟨by rw [hp1, hp1', hAi, (hainv ρ' href).1, (hbinv ρ' href).1],
      by rw [hp2, hp2', hAi', (hainv ρ' href).2.1, (hbinv ρ' href).2.1], hUi⟩
  | .plam _ hpt hpt' htt => by
    have ihpt := sound_ty hpt
    have ihpt' := sound_ty hpt'
    have iht := sound_eq htt
    refine ⟨ihpt.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hm1, hinv1⟩ := ihpt.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hm2, hinv2⟩ := ihpt'.2 ρ γ hρ hΦ hγ
    obtain ⟨_, _, hp1⟩ := interp_plam_inv (TyCode_mem_ne_empty hPTy hm1)
    obtain ⟨_, _, hp2⟩ := interp_plam_inv (TyCode_mem_ne_empty hPTy hm2)
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    have heq := (iht.2 (extI ρ .a) γ hρa hΦa hγa).2.2.2.1
    exact ⟨hPTy, hm1, hm2, by rw [hp1, hp2, heq], fun ρ' href =>
      ⟨(hinv1 ρ' href).1, (hinv2 ρ' href).1, (hinv1 ρ' href).2⟩⟩
  | @EqTm.papp _ _ _ A a b p p' r _ hpp _ _ _ => by
    have ihp := sound_eq hpp
    refine ⟨ihp.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hm1, hm2, heq, hinv⟩ := ihp.2 ρ γ hρ hΦ hγ
    obtain ⟨hA0, hA1, hATy, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    rw [hPEq, mem_El_pathC] at hm1 hm2
    have hAr : interp (A.dinst r) ρ γ = interp A (extI ρ .a) γ := const_line_dinst hρ hA0 hA1
    refine ⟨hAr ▸ hATy, by simp only [interp, hAr]; exact hm1.1,
      by simp only [interp, hAr]; exact hm2.1, heq, fun ρ' href => ?_⟩
    obtain ⟨hp1, hp2, hPi⟩ := hinv ρ' href
    have hPTy' : TyCode (interp (.path A a b) ρ' γ) := hPi ▸ hPTy
    obtain ⟨hA0', hA1', _, hPEq'⟩ := interp_path_inv (TyCode_ne_empty hPTy')
    have hAr' : interp (A.dinst r) ρ' γ = interp A (extI ρ' .a) γ := const_line_dinst href.2.1 hA0' hA1'
    exact ⟨hp1, hp2, by rw [hAr, hAr']; exact (pathC_inj (hPEq.symm.trans (hPi.trans hPEq'))).1⟩
  | @EqTm.split _ _ _ A φ ψ t t' u u' hs1 hs2 htt huu => by
    have ihs1 := sound_ty hs1
    have ihs2 := sound_ty hs2
    have iht := sound_eq htt
    have ihu := sound_eq huu
    refine ⟨ihs1.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hATy, hm1, hinv1⟩ := ihs1.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hm2, hinv2⟩ := ihs2.2 ρ γ hρ hΦ hγ
    have hne1 := TyCode_mem_ne_empty hATy hm1
    have hne2 := TyCode_mem_ne_empty hATy hm2
    have heq : interp (.split φ t ψ u) ρ γ = interp (.split φ t' ψ u') ρ γ := by
      dsimp only [interp] at hne1 hne2 ⊢
      by_cases hφ : φ.eval ρ = .one
      · have htEq := (iht.2 ρ γ hρ (meet_one_iff.2 ⟨hΦ, hφ⟩) hγ).2.2.2.1
        by_cases hψ : ψ.eval ρ = .one
        · simp only [hφ, hψ, and_self, ite_true] at hne1 hne2 ⊢
          split at hne1
          · next h1 =>
            split at hne2
            · next h2 => rw [if_pos h1, if_pos h2]; exact htEq
            · exact absurd rfl hne2
          · exact absurd rfl hne1
        · simp only [hφ, hψ, and_false, ite_false, ite_true]; exact htEq
      · by_cases hψ : ψ.eval ρ = .one
        · have huEq := (ihu.2 ρ γ hρ (meet_one_iff.2 ⟨hΦ, hψ⟩) hγ).2.2.2.1
          simp only [hφ, hψ, false_and, ite_false, ite_true]; exact huEq
        · simp only [hφ, hψ, false_and, ite_false] at hne1
          exact absurd rfl hne1
    exact ⟨hATy, hm1, hm2, heq, fun ρ' href =>
      ⟨(hinv1 ρ' href).1, (hinv2 ρ' href).1, (hinv1 ρ' href).2⟩⟩
  | .transp ht1 ht2 _ _ _ haa => by
    have iht1 := sound_ty ht1
    have iht2 := sound_ty ht2
    have iha := sound_eq haa
    refine ⟨iht1.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hATy, hm1, hinv1⟩ := iht1.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hm2, hinv2⟩ := iht2.2 ρ γ hρ hΦ hγ
    obtain ⟨_, _, _, _, htr1⟩ := interp_transp_inv (TyCode_mem_ne_empty hATy hm1)
    obtain ⟨_, _, _, _, htr2⟩ := interp_transp_inv (TyCode_mem_ne_empty hATy hm2)
    have haeq := (iha.2 ρ γ hρ hΦ hγ).2.2.2.1
    exact ⟨hATy, hm1, hm2, by rw [htr1, htr2, haeq], fun ρ' href =>
      ⟨(hinv1 ρ' href).1, (hinv2 ρ' href).1, (hinv1 ρ' href).2⟩⟩
  | .hcomp hh1 hh2 _ _ _ _ haa => by
    have ihh1 := sound_ty hh1
    have ihh2 := sound_ty hh2
    have iha := sound_eq haa
    refine ⟨ihh1.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hATy, hm1, hinv1⟩ := ihh1.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hm2, hinv2⟩ := ihh2.2 ρ γ hρ hΦ hγ
    obtain ⟨_, _, _, hhc1⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hATy hm1)
    obtain ⟨_, _, _, hhc2⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hATy hm2)
    have haeq := (iha.2 ρ γ hρ hΦ hγ).2.2.2.1
    exact ⟨hATy, hm1, hm2, by rw [hhc1, hhc2, haeq], fun ρ' href =>
      ⟨(hinv1 ρ' href).1, (hinv2 ρ' href).1, (hinv1 ρ' href).2⟩⟩
  | @EqTm.ipi _ _ _ A A' _ hΓ hAA => by
    have hw := sound_wf hΓ
    have ihA := sound_eq hAA
    refine ⟨hw, fun ρ γ hρ hΦ hγ => ?_⟩
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    obtain ⟨hU, hAm, hAm', hAeq, hAinv⟩ := ihA.2 (extI ρ .a) γ hρa hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hAm hAm'
    have hAWF := (mem_El_univC.1 hAm).2
    have hAWF' := (mem_El_univC.1 hAm').2
    have hATy : TyCode (interp A (extI ρ .a) γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF
    have hATy' : TyCode (interp A' (extI ρ .a) γ) := TyCode_of_WF (Nat.le_succ_of_le hl) hAWF'
    have hA0 : interp A (extI ρ .zero) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .zero) (refines_extI_a hρ (by decide))).1.symm
    have hA1 : interp A (extI ρ .one) γ = interp A (extI ρ .a) γ :=
      (hAinv (extI ρ .one) (refines_extI_a hρ (by decide))).1.symm
    have hA0' : interp A' (extI ρ .zero) γ = interp A' (extI ρ .a) γ :=
      (hAinv (extI ρ .zero) (refines_extI_a hρ (by decide))).2.1.symm
    have hA1' : interp A' (extI ρ .one) γ = interp A' (extI ρ .a) γ :=
      (hAinv (extI ρ .one) (refines_extI_a hρ (by decide))).2.1.symm
    have hi1 : interp (.ipi A) ρ γ = ipiC (interp A (extI ρ .a) γ) := if_pos ⟨hA0, hA1, hATy⟩
    have hi2 : interp (.ipi A') ρ γ = ipiC (interp A' (extI ρ .a) γ) := if_pos ⟨hA0', hA1', hATy'⟩
    refine ⟨hU,
      by rw [show interp (.univ _) ρ γ = univC _ from if_pos hl, hi1]; exact WF_mem_univC hl (WF_ipi hAWF),
      by rw [show interp (.univ _) ρ γ = univC _ from if_pos hl, hi2]; exact WF_mem_univC hl (WF_ipi hAWF'),
      by rw [hi1, hi2, hAeq], fun ρ' href => ?_⟩
    obtain ⟨hAi, hAi', hUi⟩ := hAinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))
    have hA0r : interp A (extI ρ' .zero) γ = interp A (extI ρ' .a) γ := by
      rw [← hAi]; exact (hAinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have hA1r : interp A (extI ρ' .one) γ = interp A (extI ρ' .a) γ := by
      rw [← hAi]; exact (hAinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have hA0r' : interp A' (extI ρ' .zero) γ = interp A' (extI ρ' .a) γ := by
      rw [← hAi']; exact (hAinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).2.1.symm
    have hA1r' : interp A' (extI ρ' .one) γ = interp A' (extI ρ' .a) γ := by
      rw [← hAi']; exact (hAinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).2.1.symm
    have hi1' : interp (.ipi A) ρ' γ = ipiC (interp A (extI ρ' .a) γ) := if_pos ⟨hA0r, hA1r, hAi ▸ hATy⟩
    have hi2' : interp (.ipi A') ρ' γ = ipiC (interp A' (extI ρ' .a) γ) := if_pos ⟨hA0r', hA1r', hAi' ▸ hATy'⟩
    exact ⟨by rw [hi1, hi1', hAi], by rw [hi2, hi2', hAi'], hUi⟩
  | @EqTm.ilam _ _ _ A t t' _ hI htt => by
    have ihI := sound_ty hI
    have iht := sound_eq htt
    refine ⟨ihI.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hIm, hIinv⟩ := ihI.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hIm
    have hITy : TyCode (interp (.ipi A) ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hIm).2
    obtain ⟨_, _, _, hIEq⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
    have hρa : K3Asg (extI ρ .a) := k3Asg_extI hρ (by decide)
    have hΦa : (I.shift Φ).eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK (extI ρ .a) Γ.dshift γ := (envOK_dshift ρ .a Γ γ).2 hγ
    obtain ⟨_, hm1, hm2, heq, htinv⟩ := iht.2 (extI ρ .a) γ hρa hΦa hγa
    have ht0 : interp t (extI ρ .zero) γ = interp t (extI ρ .a) γ :=
      (htinv (extI ρ .zero) (refines_extI_a hρ (by decide))).1.symm
    have ht1 : interp t (extI ρ .one) γ = interp t (extI ρ .a) γ :=
      (htinv (extI ρ .one) (refines_extI_a hρ (by decide))).1.symm
    have ht0' : interp t' (extI ρ .zero) γ = interp t' (extI ρ .a) γ :=
      (htinv (extI ρ .zero) (refines_extI_a hρ (by decide))).2.1.symm
    have ht1' : interp t' (extI ρ .one) γ = interp t' (extI ρ .a) γ :=
      (htinv (extI ρ .one) (refines_extI_a hρ (by decide))).2.1.symm
    have hp1 : interp (.plam t) ρ γ = interp t (extI ρ .a) γ := interp_plam_of ht0 ht1
    have hp2 : interp (.plam t') ρ γ = interp t' (extI ρ .a) γ := interp_plam_of ht0' ht1'
    refine ⟨hITy, by rw [hIEq, El_ipiC, hp1]; exact hm1,
      by rw [hIEq, El_ipiC, hp2]; exact hm2, by rw [hp1, hp2, heq], fun ρ' href => ?_⟩
    obtain ⟨hti, hti', _⟩ := htinv (extI ρ' .a) (href.extI (by decide) (by decide) (Or.inl rfl))
    have ht0r : interp t (extI ρ' .zero) γ = interp t (extI ρ' .a) γ := by
      rw [← hti]; exact (htinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have ht1r : interp t (extI ρ' .one) γ = interp t (extI ρ' .a) γ := by
      rw [← hti]; exact (htinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).1.symm
    have ht0r' : interp t' (extI ρ' .zero) γ = interp t' (extI ρ' .a) γ := by
      rw [← hti']; exact (htinv (extI ρ' .zero) (href.extI (by decide) (by decide) (Or.inr rfl))).2.1.symm
    have ht1r' : interp t' (extI ρ' .one) γ = interp t' (extI ρ' .a) γ := by
      rw [← hti']; exact (htinv (extI ρ' .one) (href.extI (by decide) (by decide) (Or.inr rfl))).2.1.symm
    have hp1' : interp (.plam t) ρ' γ = interp t (extI ρ' .a) γ := interp_plam_of ht0r ht1r
    have hp2' : interp (.plam t') ρ' γ = interp t' (extI ρ' .a) γ := interp_plam_of ht0r' ht1r'
    exact ⟨by rw [hp1, hp1', hti], by rw [hp2, hp2', hti'], (hIinv ρ' href).1⟩
  | @EqTm.iapp _ _ _ A p p' r _ hpp _ _ _ => by
    have ihp := sound_eq hpp
    refine ⟨ihp.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hITy, hm1, hm2, heq, hinv⟩ := ihp.2 ρ γ hρ hΦ hγ
    obtain ⟨hA0, hA1, hATy, hIEq⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
    rw [hIEq, El_ipiC] at hm1 hm2
    have hAr : interp (A.dinst r) ρ γ = interp A (extI ρ .a) γ := const_line_dinst hρ hA0 hA1
    refine ⟨hAr ▸ hATy, by simp only [interp, hAr]; exact hm1,
      by simp only [interp, hAr]; exact hm2, heq, fun ρ' href => ?_⟩
    obtain ⟨hp1, hp2, hIi⟩ := hinv ρ' href
    have hITy' : TyCode (interp (.ipi A) ρ' γ) := hIi ▸ hITy
    obtain ⟨hA0', hA1', _, hIEq'⟩ := interp_ipi_inv (TyCode_ne_empty hITy')
    have hAr' : interp (A.dinst r) ρ' γ = interp A (extI ρ' .a) γ := const_line_dinst href.2.1 hA0' hA1'
    exact ⟨hp1, hp2, by rw [hAr, hAr']; exact ipiC_inj (hIEq.symm.trans (hIi.trans hIEq'))⟩
  | .piInjDom hpi => by
    have ih := sound_eq hpi
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hm1 hm2
    have hwf1 := (mem_El_univC.1 hm1).2
    have hwf2 := (mem_El_univC.1 hm2).2
    obtain ⟨_, hpi1⟩ := interp_pi_inv (WF_ne_empty hwf1)
    obtain ⟨_, hpi2⟩ := interp_pi_inv (WF_ne_empty hwf2)
    have hAeq := (piC_inj (hpi1.symm.trans (heq.trans hpi2))).1
    refine ⟨hU, by rw [hUe]; exact WF_mem_univC hl (WF_pi_inv (hpi1 ▸ hwf1)).1,
      by rw [hUe]; exact WF_mem_univC hl (WF_pi_inv (hpi2 ▸ hwf2)).1, hAeq, fun ρ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv ρ' href
    obtain ⟨_, hpi1'⟩ := interp_pi_inv (hi1 ▸ WF_ne_empty hwf1)
    obtain ⟨_, hpi2'⟩ := interp_pi_inv (hi2 ▸ WF_ne_empty hwf2)
    exact ⟨(piC_inj (hpi1.symm.trans (hi1.trans hpi1'))).1,
      (piC_inj (hpi2.symm.trans (hi2.trans hpi2'))).1, hUi⟩
  | .piInjCod hpi ha => by
    have ih := sound_eq hpi
    have iha := sound_ty ha
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hm1 hm2
    have hwf1 := (mem_El_univC.1 hm1).2
    have hwf2 := (mem_El_univC.1 hm2).2
    obtain ⟨_, hpi1⟩ := interp_pi_inv (WF_ne_empty hwf1)
    obtain ⟨_, hpi2⟩ := interp_pi_inv (WF_ne_empty hwf2)
    obtain ⟨hAeq, hBeq⟩ := piC_inj (hpi1.symm.trans (heq.trans hpi2))
    obtain ⟨_, ham, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    refine ⟨hU,
      by rw [hUe, interp_inst]; exact WF_mem_univC hl ((WF_pi_inv (hpi1 ▸ hwf1)).2 _ ham),
      by rw [hUe, interp_inst]; exact WF_mem_univC hl ((WF_pi_inv (hpi2 ▸ hwf2)).2 _ (hAeq ▸ ham)),
      by rw [interp_inst, interp_inst]; exact hBeq _ ham, fun ρ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv ρ' href
    obtain ⟨hai, _⟩ := hainv ρ' href
    obtain ⟨_, hpi1'⟩ := interp_pi_inv (hi1 ▸ WF_ne_empty hwf1)
    obtain ⟨_, hpi2'⟩ := interp_pi_inv (hi2 ▸ WF_ne_empty hwf2)
    exact ⟨by rw [interp_inst, interp_inst, ← hai]; exact (piC_inj (hpi1.symm.trans (hi1.trans hpi1'))).2 _ ham,
      by rw [interp_inst, interp_inst, ← hai]; exact (piC_inj (hpi2.symm.trans (hi2.trans hpi2'))).2 _ (hAeq ▸ ham), hUi⟩
  | .sigmaInjDom hsg => by
    have ih := sound_eq hsg
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hm1 hm2
    have hwf1 := (mem_El_univC.1 hm1).2
    have hwf2 := (mem_El_univC.1 hm2).2
    obtain ⟨_, hsg1⟩ := interp_sigma_inv (WF_ne_empty hwf1)
    obtain ⟨_, hsg2⟩ := interp_sigma_inv (WF_ne_empty hwf2)
    have hAeq := (sigmaC_inj (hsg1.symm.trans (heq.trans hsg2))).1
    refine ⟨hU, by rw [hUe]; exact WF_mem_univC hl (WF_sigma_inv (hsg1 ▸ hwf1)).1,
      by rw [hUe]; exact WF_mem_univC hl (WF_sigma_inv (hsg2 ▸ hwf2)).1, hAeq, fun ρ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv ρ' href
    obtain ⟨_, hsg1'⟩ := interp_sigma_inv (hi1 ▸ WF_ne_empty hwf1)
    obtain ⟨_, hsg2'⟩ := interp_sigma_inv (hi2 ▸ WF_ne_empty hwf2)
    exact ⟨(sigmaC_inj (hsg1.symm.trans (hi1.trans hsg1'))).1,
      (sigmaC_inj (hsg2.symm.trans (hi2.trans hsg2'))).1, hUi⟩
  | .sigmaInjCod hsg ha => by
    have ih := sound_eq hsg
    have iha := sound_ty ha
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hm1 hm2
    have hwf1 := (mem_El_univC.1 hm1).2
    have hwf2 := (mem_El_univC.1 hm2).2
    obtain ⟨_, hsg1⟩ := interp_sigma_inv (WF_ne_empty hwf1)
    obtain ⟨_, hsg2⟩ := interp_sigma_inv (WF_ne_empty hwf2)
    obtain ⟨hAeq, hBeq⟩ := sigmaC_inj (hsg1.symm.trans (heq.trans hsg2))
    obtain ⟨_, ham, hainv⟩ := iha.2 ρ γ hρ hΦ hγ
    refine ⟨hU,
      by rw [hUe, interp_inst]; exact WF_mem_univC hl ((WF_sigma_inv (hsg1 ▸ hwf1)).2 _ ham),
      by rw [hUe, interp_inst]; exact WF_mem_univC hl ((WF_sigma_inv (hsg2 ▸ hwf2)).2 _ (hAeq ▸ ham)),
      by rw [interp_inst, interp_inst]; exact hBeq _ ham, fun ρ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv ρ' href
    obtain ⟨hai, _⟩ := hainv ρ' href
    obtain ⟨_, hsg1'⟩ := interp_sigma_inv (hi1 ▸ WF_ne_empty hwf1)
    obtain ⟨_, hsg2'⟩ := interp_sigma_inv (hi2 ▸ WF_ne_empty hwf2)
    exact ⟨by rw [interp_inst, interp_inst, ← hai]; exact (sigmaC_inj (hsg1.symm.trans (hi1.trans hsg1'))).2 _ ham,
      by rw [interp_inst, interp_inst, ← hai]; exact (sigmaC_inj (hsg2.symm.trans (hi2.trans hsg2'))).2 _ (hAeq ▸ ham), hUi⟩
  | @EqTm.pathInjLine _ _ _ A A' _ _ _ _ r _ hP _ => by
    have ih := sound_eq hP
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hm1 hm2
    have hwf1 := (mem_El_univC.1 hm1).2
    have hwf2 := (mem_El_univC.1 hm2).2
    obtain ⟨hA0, hA1, _, hp1⟩ := interp_path_inv (WF_ne_empty hwf1)
    obtain ⟨hA0', hA1', _, hp2⟩ := interp_path_inv (WF_ne_empty hwf2)
    have hAr := const_line_dinst (r := r) hρ hA0 hA1
    have hAr' := const_line_dinst (r := r) hρ hA0' hA1'
    have hAeq := (pathC_inj (hp1.symm.trans (heq.trans hp2))).1
    refine ⟨hU,
      by rw [hUe, hAr]; exact WF_mem_univC hl (WF_path_inv (hp1 ▸ hwf1)).1,
      by rw [hUe, hAr']; exact WF_mem_univC hl (WF_path_inv (hp2 ▸ hwf2)).1,
      by rw [hAr, hAr', hAeq], fun ρ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv ρ' href
    obtain ⟨hA0r, hA1r, _, hp1'⟩ := interp_path_inv (hi1 ▸ WF_ne_empty hwf1)
    obtain ⟨hA0r', hA1r', _, hp2'⟩ := interp_path_inv (hi2 ▸ WF_ne_empty hwf2)
    exact ⟨by rw [hAr, const_line_dinst (r := r) href.2.1 hA0r hA1r]; exact (pathC_inj (hp1.symm.trans (hi1.trans hp1'))).1,
      by rw [hAr', const_line_dinst (r := r) href.2.1 hA0r' hA1r']; exact (pathC_inj (hp2.symm.trans (hi2.trans hp2'))).1, hUi⟩
  | @EqTm.pathInjLeft _ _ _ A _ _ _ _ _ _ hP => by
    have ih := sound_eq hP
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hm1 hm2
    have hwf1 := (mem_El_univC.1 hm1).2
    have hwf2 := (mem_El_univC.1 hm2).2
    obtain ⟨hA0, _, hATy, hp1⟩ := interp_path_inv (WF_ne_empty hwf1)
    obtain ⟨_, _, _, hp2⟩ := interp_path_inv (WF_ne_empty hwf2)
    obtain ⟨hAeq, haeq, _⟩ := pathC_inj (hp1.symm.trans (heq.trans hp2))
    have hAd0 : interp (A.dinst .zero) ρ γ = interp A (extI ρ .a) γ := by
      rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0]
    refine ⟨hAd0 ▸ hATy,
      by rw [hAd0]; exact (WF_path_inv (hp1 ▸ hwf1)).2.1,
      by rw [hAd0, hAeq]; exact (WF_path_inv (hp2 ▸ hwf2)).2.1, haeq, fun ρ' href => ?_⟩
    obtain ⟨hi1, hi2, _⟩ := hinv ρ' href
    obtain ⟨hA0r, _, _, hp1'⟩ := interp_path_inv (hi1 ▸ WF_ne_empty hwf1)
    obtain ⟨_, _, _, hp2'⟩ := interp_path_inv (hi2 ▸ WF_ne_empty hwf2)
    have hAd0' : interp (A.dinst .zero) ρ' γ = interp A (extI ρ' .a) γ := by
      rw [interp_dinst, show I.zero.eval ρ' = .zero from rfl, hA0r]
    exact ⟨(pathC_inj (hp1.symm.trans (hi1.trans hp1'))).2.1,
      (pathC_inj (hp2.symm.trans (hi2.trans hp2'))).2.1,
      by rw [hAd0, hAd0']; exact (pathC_inj (hp1.symm.trans (hi1.trans hp1'))).1⟩
  | @EqTm.pathInjRight _ _ _ A _ _ _ _ _ _ hP => by
    have ih := sound_eq hP
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hm1 hm2
    have hwf1 := (mem_El_univC.1 hm1).2
    have hwf2 := (mem_El_univC.1 hm2).2
    obtain ⟨_, hA1, hATy, hp1⟩ := interp_path_inv (WF_ne_empty hwf1)
    obtain ⟨_, _, _, hp2⟩ := interp_path_inv (WF_ne_empty hwf2)
    obtain ⟨hAeq, _, hbeq⟩ := pathC_inj (hp1.symm.trans (heq.trans hp2))
    have hAd1 : interp (A.dinst .one) ρ γ = interp A (extI ρ .a) γ := by
      rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
    refine ⟨hAd1 ▸ hATy,
      by rw [hAd1]; exact (WF_path_inv (hp1 ▸ hwf1)).2.2,
      by rw [hAd1, hAeq]; exact (WF_path_inv (hp2 ▸ hwf2)).2.2, hbeq, fun ρ' href => ?_⟩
    obtain ⟨hi1, hi2, _⟩ := hinv ρ' href
    obtain ⟨_, hA1r, _, hp1'⟩ := interp_path_inv (hi1 ▸ WF_ne_empty hwf1)
    obtain ⟨_, _, _, hp2'⟩ := interp_path_inv (hi2 ▸ WF_ne_empty hwf2)
    have hAd1' : interp (A.dinst .one) ρ' γ = interp A (extI ρ' .a) γ := by
      rw [interp_dinst, show I.one.eval ρ' = .one from rfl, hA1r]
    exact ⟨(pathC_inj (hp1.symm.trans (hi1.trans hp1'))).2.2,
      (pathC_inj (hp2.symm.trans (hi2.trans hp2'))).2.2,
      by rw [hAd1, hAd1']; exact (pathC_inj (hp1.symm.trans (hi1.trans hp1'))).1⟩
  | @EqTm.ipiInj _ _ _ A A' r _ hI _ => by
    have ih := sound_eq hI
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hm1, hm2, heq, hinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hm1 hm2
    have hwf1 := (mem_El_univC.1 hm1).2
    have hwf2 := (mem_El_univC.1 hm2).2
    obtain ⟨hA0, hA1, _, hi1⟩ := interp_ipi_inv (WF_ne_empty hwf1)
    obtain ⟨hA0', hA1', _, hi2⟩ := interp_ipi_inv (WF_ne_empty hwf2)
    have hAr := const_line_dinst (r := r) hρ hA0 hA1
    have hAr' := const_line_dinst (r := r) hρ hA0' hA1'
    have hAeq := ipiC_inj (hi1.symm.trans (heq.trans hi2))
    refine ⟨hU,
      by rw [hUe, hAr]; exact WF_mem_univC hl (WF_ipi_inv (hi1 ▸ hwf1)),
      by rw [hUe, hAr']; exact WF_mem_univC hl (WF_ipi_inv (hi2 ▸ hwf2)),
      by rw [hAr, hAr', hAeq], fun ρ' href => ?_⟩
    obtain ⟨hr1, hr2, hUi⟩ := hinv ρ' href
    obtain ⟨hA0r, hA1r, _, hi1'⟩ := interp_ipi_inv (hr1 ▸ WF_ne_empty hwf1)
    obtain ⟨hA0r', hA1r', _, hi2'⟩ := interp_ipi_inv (hr2 ▸ WF_ne_empty hwf2)
    exact ⟨by rw [hAr, const_line_dinst (r := r) href.2.1 hA0r hA1r]; exact ipiC_inj (hi1.symm.trans (hr1.trans hi1')),
      by rw [hAr', const_line_dinst (r := r) href.2.1 hA0r' hA1r']; exact ipiC_inj (hi2.symm.trans (hr2.trans hi2')), hUi⟩
  | .noConf hcl hXY ht _ => by
    have ihXY := sound_eq hXY
    have iht := sound_ty ht
    refine ⟨iht.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hU, hXm, _, hEq, _⟩ := ihXY.2 ρ γ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU
    rw [hUe] at hXm
    have hXTy : TyCode (interp _ ρ γ) := TyCode_of_WF (Nat.le_succ_of_le hl) (mem_El_univC.1 hXm).2
    exact False.elim (headClash_absurd hcl hXTy hEq)
  | @EqTm.piBeta _ _ _ A t a _ hred => by
    have ih := sound_ty hred
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    have hne := TyCode_mem_ne_empty hT hm
    dsimp only [interp] at hne ⊢
    by_cases hATy : TyCode (interp A ρ γ)
    · rw [if_pos hATy] at hne ⊢
      by_cases ha : interp a ρ γ ∈ El (interp A ρ γ)
      · rw [appVal_lamVal ha, interp_inst]
      · rw [appVal_lamVal_not_mem ha] at hne; exact absurd rfl hne
    · rw [if_neg hATy, appVal_empty] at hne; exact absurd rfl hne
  | .piEta hf => by
    have ih := sound_ty hf
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hpiTy, hfm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hATy, hpiEq⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
    rw [hpiEq, mem_El_piC] at hfm
    obtain ⟨fv, _, hfeq⟩ := hfm
    simp only [interp, if_pos hATy, interp_shift, extE]
    rw [hfeq]
    exact lamVal_congr fun x hx => (appVal_lamVal hx).symm
  | .fstBeta hred => by
    refine semEq_of_eq_left (sound_ty hred) fun ρ γ _ _ _ => ?_
    simp only [interp, fstVal_pairVal]
  | .sndBeta hred => by
    refine semEq_of_eq_left (sound_ty hred) fun ρ γ _ _ _ => ?_
    simp only [interp, sndVal_pairVal]
  | .sigmaEta hp => by
    have ih := sound_ty hp
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hsgTy, hpm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
    rw [hsgEq, mem_El_sigmaC] at hpm
    obtain ⟨x, _, y, _, hpeq⟩ := hpm
    simp only [interp, hpeq, fstVal_pairVal, sndVal_pairVal]
  | .pathBeta hred => by
    have ih := sound_ty hred
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    have hne : interp (.plam _) ρ γ ≠ ZF.empty := TyCode_mem_ne_empty hT hm
    obtain ⟨h0, h1, hpl⟩ := interp_plam_inv hne
    change interp (.plam _) ρ γ = _
    rw [hpl, const_line_dinst hρ h0 h1]
  | .pathEta hp => by
    refine semEq_of_eq_left (sound_ty hp) fun ρ γ _ _ _ => ?_
    simp only [interp, interp_dshift, and_self, ite_true]
  | .ipiEta hp => by
    refine semEq_of_eq_left (sound_ty hp) fun ρ γ _ _ _ => ?_
    simp only [interp, interp_dshift, and_self, ite_true]
  | @EqTm.pathZero _ _ _ A a b p hp => by
    have ih := sound_ty hp
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hpm, hpinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨hA0, _, hATy, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    rw [hPEq, mem_El_pathC] at hpm
    have hAd0 : interp (A.dinst .zero) ρ γ = interp A (extI ρ .a) γ := by
      rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0]
    refine ⟨hAd0 ▸ hATy, by simp only [interp, hAd0]; exact hpm.1,
      by rw [hAd0, ← hpm.2.1]; exact hpm.1, hpm.2.1, fun ρ' href => ?_⟩
    obtain ⟨hpi, hPi⟩ := hpinv ρ' href
    have hPTy' : TyCode (interp (.path A a b) ρ' γ) := hPi ▸ hPTy
    obtain ⟨hA0', _, _, hPEq'⟩ := interp_path_inv (TyCode_ne_empty hPTy')
    obtain ⟨hAi, hai, _⟩ := pathC_inj (hPEq.symm.trans (hPi.trans hPEq'))
    have hAd0' : interp (A.dinst .zero) ρ' γ = interp A (extI ρ' .a) γ := by
      rw [interp_dinst, show I.zero.eval ρ' = .zero from rfl, hA0']
    exact ⟨hpi, hai, by rw [hAd0, hAd0', hAi]⟩
  | @EqTm.pathOne _ _ _ A a b p hp => by
    have ih := sound_ty hp
    refine ⟨ih.1, fun ρ γ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hpm, hpinv⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨_, hA1, hATy, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    rw [hPEq, mem_El_pathC] at hpm
    have hAd1 : interp (A.dinst .one) ρ γ = interp A (extI ρ .a) γ := by
      rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
    refine ⟨hAd1 ▸ hATy, by simp only [interp, hAd1]; exact hpm.1,
      by rw [hAd1, ← hpm.2.2]; exact hpm.1, hpm.2.2, fun ρ' href => ?_⟩
    obtain ⟨hpi, hPi⟩ := hpinv ρ' href
    have hPTy' : TyCode (interp (.path A a b) ρ' γ) := hPi ▸ hPTy
    obtain ⟨_, hA1', _, hPEq'⟩ := interp_path_inv (TyCode_ne_empty hPTy')
    obtain ⟨hAi, _, hbi⟩ := pathC_inj (hPEq.symm.trans (hPi.trans hPEq'))
    have hAd1' : interp (A.dinst .one) ρ' γ = interp A (extI ρ' .a) γ := by
      rw [interp_dinst, show I.one.eval ρ' = .one from rfl, hA1']
    exact ⟨hpi, hbi, by rw [hAd1, hAd1', hAi]⟩
  | @EqTm.splitL _ _ _ φ ψ t u _ hφ hsp => by
    have ih := sound_ty hsp
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    have hne := TyCode_mem_ne_empty hT hm
    have hφ1 := entails_iff.1 hφ ρ hρ hΦ
    dsimp only [interp] at hne ⊢
    by_cases hψ1 : ψ.eval ρ = .one
    · rw [if_pos ⟨hφ1, hψ1⟩] at hne ⊢
      split at hne
      · next htu => rw [if_pos htu]
      · exact absurd rfl hne
    · rw [if_neg (fun h => hψ1 h.2), if_pos hφ1]
  | @EqTm.splitR _ _ _ φ ψ t u _ hψ hsp => by
    have ih := sound_ty hsp
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    have hne := TyCode_mem_ne_empty hT hm
    have hψ1 := entails_iff.1 hψ ρ hρ hΦ
    dsimp only [interp] at hne ⊢
    by_cases hφ1 : φ.eval ρ = .one
    · rw [if_pos ⟨hφ1, hψ1⟩] at hne ⊢
      split at hne
      · next htu => rw [if_pos htu]; exact htu
      · exact absurd rfl hne
    · rw [if_neg (fun h => hφ1 h.1), if_neg hφ1, if_pos hψ1]
  | .transpFace _ htr => by
    have ih := sound_ty htr
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .hcompFace hφ hhc => by
    have ih := sound_ty hhc
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    obtain ⟨_, _, htube, hEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
    have hφ1 := entails_iff.1 hφ ρ hρ hΦ
    rw [hEq, interp_dinst, show I.one.eval ρ = .one from rfl, (htube hφ1).2.2]
  | .transpU htr => by
    have ih := sound_ty htr
    refine semEq_of_eq_left ih fun ρ γ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 ρ γ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .transpPi htr => by exact sound_transpPi (sound_ty htr)
  | .transpSigma htr => by exact sound_transpSigma (sound_ty htr)
  | .transpPath htr => by exact sound_transpPath (sound_ty htr)
  | .transpIPi htr => by exact sound_transpIPi (sound_ty htr)
  | .hcompIPi hhc => by exact sound_hcompIPi (sound_ty hhc)
  | .hcompPi hhc => by exact sound_hcompPi (sound_ty hhc)
  | .hcompSigma hhc => by exact sound_hcompSigma (sound_ty hhc)
  | .hcompPath hhc => by exact sound_hcompPath (sound_ty hhc)

end

/-! ## Consistency of the core fragment -/

/-- The type `(A : U₀) → A` is well-formed in the core fragment. -/
theorem bot_is_type : HasTy 0 .one [] (.pi (.univ 0) (.var 0)) (.univ 1) := by
  have hnil : Wf 0 .one [] := .nil trivial
  have hu0 : HasTy 0 .one [] (.univ 0) (.univ 1) := .univ (by decide) hnil
  have hctx : Wf 0 .one [.univ 0] := .cons hu0
  have hvar : HasTy 0 .one [.univ 0] (.var 0) (.univ 0) := .var hctx rfl
  exact .pi hu0 (.cumul (by decide) hvar)

/-- No closed term of the core fragment has the type `(A : U₀) → A`. -/
theorem consistent (t : Tm) : ¬ HasTy 0 .one [] t (.pi (.univ 0) (.var 0)) := by
  intro ht
  have ih := sound_ty ht
  let ρ : Nat → I.M4 := fun _ => .a
  let γ : Nat → V := fun _ => ZF.empty
  obtain ⟨_, hmem, _⟩ := ih.2 ρ γ (fun _ => by decide) rfl trivial
  have hpi : interp (.pi (.univ 0) (.var 0)) ρ γ = piC (univC 0) (fun x => x) := by
    simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true,
      if_pos (TyCode_univC (l := 0) (by decide)), extE]
  rw [hpi, mem_El_piC] at hmem
  obtain ⟨f, hf, _⟩ := hmem
  have hempty := hf emptyC emptyC_mem_univC0
  rw [El_emptyC] at hempty
  exact ZF.not_mem_empty _ hempty

end LyrenSoundness.SetModel
