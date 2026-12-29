import KubusCore.Meta.Cof
import LyrenSoundness.SetModel.Codes

/-!
# Interpretation of raw syntax in the set model

Interval variables range over the three-element Kleene algebra `{0, a, 1}` (`isK3` inside
`KubusCore.I.M4`). Values are plain sets in `V`, without stages. Path types denote the
subset of elements equal to both endpoints, `plam` and `papp` are the identity on
dimension-constant values, and `transp` and `hcomp` return their base after defensive
checks.

Because values do not depend on stages, renaming and substitution commute with
interpretation unconditionally for all raw terms.
-/

namespace LyrenSoundness.SetModel

attribute [local instance] Classical.propDecidable

open KubusCore KubusCore.Meta

/-! ## Interval assignments and refinement -/

/-- Extend an interval assignment by a value at index `0`. -/
def extI (ρ : Nat → I.M4) (v : I.M4) : Nat → I.M4
  | 0 => v
  | n + 1 => ρ n

/-- Extend a term environment by a value at index `0`. -/
def extE (γ : Nat → V) (v : V) : Nat → V
  | 0 => v
  | n + 1 => γ n

/-- Refinement on `K3`: `a` ("neither 0 nor 1") specializes to `0`, `a`, or `1`. -/
def RefinesVal (x y : I.M4) : Prop := x = y ∨ x = .a

/-- Pointwise refinement between Kleene interval assignments. -/
def Refines (ρ ρ' : Nat → I.M4) : Prop :=
  K3Asg ρ ∧ K3Asg ρ' ∧ ∀ i, RefinesVal (ρ i) (ρ' i)

theorem refinesVal_refl (x : I.M4) : RefinesVal x x := Or.inl rfl

theorem refines_refl {ρ : Nat → I.M4} (hρ : K3Asg ρ) : Refines ρ ρ :=
  ⟨hρ, hρ, fun _ => Or.inl rfl⟩

theorem refinesVal_neg {x y : I.M4} (hx : isK3 x) (hy : isK3 y) (h : RefinesVal x y) :
    RefinesVal x.neg y.neg := by
  unfold RefinesVal isK3 at *
  cases x <;> cases y <;> simp_all <;> decide

theorem refinesVal_meet {x x' y y' : I.M4} (hx : isK3 x) (hx' : isK3 x')
    (hy : isK3 y) (hy' : isK3 y') (h1 : RefinesVal x x') (h2 : RefinesVal y y') :
    RefinesVal (x.meet y) (x'.meet y') := by
  unfold RefinesVal isK3 at *
  cases x <;> cases x' <;> cases y <;> cases y' <;> simp_all <;> decide

theorem refinesVal_join {x x' y y' : I.M4} (hx : isK3 x) (hx' : isK3 x')
    (hy : isK3 y) (hy' : isK3 y') (h1 : RefinesVal x x') (h2 : RefinesVal y y') :
    RefinesVal (x.join y) (x'.join y') := by
  unfold RefinesVal isK3 at *
  cases x <;> cases x' <;> cases y <;> cases y' <;> simp_all <;> decide

/-- Evaluating any interval term is monotone with respect to refinement. -/
theorem Refines.eval {ρ ρ' : Nat → I.M4} (h : Refines ρ ρ') (r : I) :
    RefinesVal (r.eval ρ) (r.eval ρ') := by
  induction r with
  | zero => exact Or.inl rfl
  | one => exact Or.inl rfl
  | var i => exact h.2.2 i
  | neg r ih => exact refinesVal_neg (eval_k3 h.1 r) (eval_k3 h.2.1 r) ih
  | and r s ihr ihs =>
    exact refinesVal_meet (eval_k3 h.1 r) (eval_k3 h.2.1 r) (eval_k3 h.1 s) (eval_k3 h.2.1 s) ihr ihs
  | or r s ihr ihs =>
    exact refinesVal_join (eval_k3 h.1 r) (eval_k3 h.2.1 r) (eval_k3 h.1 s) (eval_k3 h.2.1 s) ihr ihs

/-- Faces that hold at `ρ` continue to hold at every refinement `ρ'`. -/
theorem Refines.eval_one {ρ ρ' : Nat → I.M4} (h : Refines ρ ρ') {r : I}
    (hr : r.eval ρ = .one) : r.eval ρ' = .one := by
  rcases h.eval r with heq | ha
  · rw [← heq, hr]
  · rw [hr] at ha; cases ha

theorem k3Asg_extI {ρ : Nat → I.M4} {v : I.M4} (hρ : K3Asg ρ) (hv : isK3 v) :
    K3Asg (extI ρ v)
  | 0 => hv
  | n + 1 => hρ n

theorem Refines.extI {ρ ρ' : Nat → I.M4} {v v' : I.M4}
    (h : Refines ρ ρ') (hv : isK3 v) (hv' : isK3 v') (hvv : RefinesVal v v') :
    Refines (SetModel.extI ρ v) (SetModel.extI ρ' v') :=
  ⟨k3Asg_extI h.1 hv, k3Asg_extI h.2.1 hv', fun | 0 => hvv | n + 1 => h.2.2 n⟩

theorem refines_extI_a {ρ : Nat → I.M4} {v : I.M4} (hρ : K3Asg ρ) (hv : isK3 v) :
    Refines (extI ρ .a) (extI ρ v) :=
  (refines_refl hρ).extI (by decide) hv (Or.inr rfl)

theorem eval_shift_extI (r : I) (ρ : Nat → I.M4) (v : I.M4) :
    r.shift.eval (extI ρ v) = r.eval ρ := by
  rw [I.shift, eval_ren]; rfl

theorem eval_K3_cases {ρ : Nat → I.M4} (hρ : K3Asg ρ) (r : I) :
    r.eval ρ = .zero ∨ r.eval ρ = .a ∨ r.eval ρ = .one := by
  have hk := eval_k3 hρ r
  unfold isK3 at hk
  cases h : r.eval ρ <;> simp_all

/-! ## Interpretation of raw terms -/

/-- Defensive set-valued interpretation of raw terms. -/
noncomputable def interp : Tm → (Nat → I.M4) → (Nat → V) → V
  | .var x, _, γ => γ x
  | .univ l, _, _ => if l ≤ maxLevel then univC l else ZF.empty
  | .pi A B, ρ, γ =>
      let C := interp A ρ γ
      if TyCode C then piC C (fun x => interp B ρ (extE γ x)) else ZF.empty
  | .lam A t, ρ, γ =>
      let C := interp A ρ γ
      if TyCode C then lamVal (El C) (fun x => interp t ρ (extE γ x)) else ZF.empty
  | .app f a, ρ, γ => appVal (interp f ρ γ) (interp a ρ γ)
  | .sigma A B, ρ, γ =>
      let C := interp A ρ γ
      if TyCode C then sigmaC C (fun x => interp B ρ (extE γ x)) else ZF.empty
  | .pair a b, ρ, γ => pairVal (interp a ρ γ) (interp b ρ γ)
  | .fst p, ρ, γ => fstVal (interp p ρ γ)
  | .snd p, ρ, γ => sndVal (interp p ρ γ)
  | .path A a b, ρ, γ =>
      let C0 := interp A (extI ρ .zero) γ
      let Ca := interp A (extI ρ .a) γ
      let C1 := interp A (extI ρ .one) γ
      if C0 = Ca ∧ C1 = Ca ∧ TyCode Ca then
        pathC Ca (interp a ρ γ) (interp b ρ γ)
      else ZF.empty
  | .plam t, ρ, γ =>
      let v0 := interp t (extI ρ .zero) γ
      let va := interp t (extI ρ .a) γ
      let v1 := interp t (extI ρ .one) γ
      if v0 = va ∧ v1 = va then va else ZF.empty
  | .papp p _, ρ, γ => interp p ρ γ
  | .ipi A, ρ, γ =>
      let C0 := interp A (extI ρ .zero) γ
      let Ca := interp A (extI ρ .a) γ
      let C1 := interp A (extI ρ .one) γ
      if C0 = Ca ∧ C1 = Ca ∧ TyCode Ca then ipiC Ca else ZF.empty
  | .split φ t ψ u, ρ, γ =>
      if φ.eval ρ = .one ∧ ψ.eval ρ = .one then
        if interp t ρ γ = interp u ρ γ then interp t ρ γ else ZF.empty
      else if φ.eval ρ = .one then interp t ρ γ
      else if ψ.eval ρ = .one then interp u ρ γ
      else ZF.empty
  | .abort, _, _ => ZF.empty
  | .transp A _ a, ρ, γ =>
      let C0 := interp A (extI ρ .zero) γ
      let Ca := interp A (extI ρ .a) γ
      let C1 := interp A (extI ρ .one) γ
      let v := interp a ρ γ
      if C0 = Ca ∧ C1 = Ca ∧ TyCode Ca ∧ v ∈ El Ca then v else ZF.empty
  | .hcomp A φ u a, ρ, γ =>
      let C := interp A ρ γ
      let v := interp a ρ γ
      if TyCode C ∧ v ∈ El C ∧
          (φ.eval ρ = .one →
            interp u (extI ρ .zero) γ = v ∧
            interp u (extI ρ .a) γ = v ∧
            interp u (extI ρ .one) γ = v) then
        v
      else ZF.empty
  | _, _, _ => ZF.empty

/-! ## Renaming and substitution lemmas (unconditional on raw terms) -/

private theorem extE_comp_upRen (γ : Nat → V) (r : Nat → Nat) (x : V) :
    (fun n => extE γ x (Tm.upRen r n)) = extE (fun n => γ (r n)) x := by
  funext n; cases n <;> rfl

private theorem extI_comp_upRen (ρ : Nat → I.M4) (d : Nat → Nat) (v : I.M4) :
    (fun i => extI ρ v (Tm.upRen d i)) = extI (fun i => ρ (d i)) v := by
  funext i; cases i <;> rfl

theorem interp_ren (t : Tm) : ∀ (r d : Nat → Nat) (ρ : Nat → I.M4) (γ : Nat → V),
    interp (t.ren r d) ρ γ = interp t (fun i => ρ (d i)) (fun n => γ (r n)) := by
  induction t with
  | var x => intro _ _ _ _; rfl
  | univ l => intro _ _ _ _; rfl
  | pi A B ihA ihB =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihA, ihB, extE_comp_upRen]
  | lam A t ihA iht =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihA, iht, extE_comp_upRen]
  | app f a ihf iha =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihf, iha]
  | sigma A B ihA ihB =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihA, ihB, extE_comp_upRen]
  | pair a b iha ihb =>
    intro r d ρ γ
    simp only [Tm.ren, interp, iha, ihb]
  | fst p ihp =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihp]
  | snd p ihp =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihp]
  | path A a b ihA iha ihb =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihA, iha, ihb, extI_comp_upRen]
  | plam t iht =>
    intro r d ρ γ
    simp only [Tm.ren, interp, iht, extI_comp_upRen]
  | papp p s ihp =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihp]
  | ipi A ihA =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihA, extI_comp_upRen]
  | split φ t ψ u iht ihu =>
    intro r d ρ γ
    simp only [Tm.ren, interp, iht, ihu, eval_ren]
  | abort => intro _ _ _ _; rfl
  | transp A φ a ihA iha =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihA, iha, extI_comp_upRen]
  | hcomp A φ u a ihA ihu iha =>
    intro r d ρ γ
    simp only [Tm.ren, interp, ihA, ihu, iha, eval_ren, extI_comp_upRen]
  | _ => intro _ _ _ _; rfl

theorem interp_shift (t : Tm) (ρ : Nat → I.M4) (γ : Nat → V) (x : V) :
    interp t.shift ρ (extE γ x) = interp t ρ γ :=
  interp_ren t Nat.succ id ρ (extE γ x)

theorem interp_dshift (t : Tm) (ρ : Nat → I.M4) (γ : Nat → V) (v : I.M4) :
    interp t.dshift (extI ρ v) γ = interp t ρ γ :=
  interp_ren t id Nat.succ (extI ρ v) γ

private theorem extE_up_subst (σ : Nat → Tm) (ρ : Nat → I.M4) (γ : Nat → V) (x : V) :
    (fun n => interp (Tm.up σ n) ρ (extE γ x)) = extE (fun n => interp (σ n) ρ γ) x := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact interp_shift (σ n) ρ γ x

private theorem extI_up_subst (τ : Nat → I) (ρ : Nat → I.M4) (v : I.M4) :
    (fun i => (I.up τ i).eval (extI ρ v)) = extI (fun i => (τ i).eval ρ) v := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact eval_shift_extI (τ i) ρ v

private theorem dshift_subst_env (σ : Nat → Tm) (ρ : Nat → I.M4) (γ : Nat → V) (v : I.M4) :
    (fun n => interp (σ n).dshift (extI ρ v) γ) = fun n => interp (σ n) ρ γ := by
  funext n; exact interp_dshift (σ n) ρ γ v

theorem interp_subst (t : Tm) : ∀ (σ : Nat → Tm) (τ : Nat → I) (ρ : Nat → I.M4) (γ : Nat → V),
    interp (t.subst σ τ) ρ γ = interp t (fun i => (τ i).eval ρ) (fun n => interp (σ n) ρ γ) := by
  induction t with
  | var x => intro _ _ _ _; rfl
  | univ l => intro _ _ _ _; rfl
  | pi A B ihA ihB =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihA, ihB, extE_up_subst]
  | lam A t ihA iht =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihA, iht, extE_up_subst]
  | app f a ihf iha =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihf, iha]
  | sigma A B ihA ihB =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihA, ihB, extE_up_subst]
  | pair a b iha ihb =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, iha, ihb]
  | fst p ihp =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihp]
  | snd p ihp =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihp]
  | path A a b ihA iha ihb =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihA, iha, ihb, extI_up_subst, dshift_subst_env]
  | plam t iht =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, iht, extI_up_subst, dshift_subst_env]
  | papp p s ihp =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihp]
  | ipi A ihA =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihA, extI_up_subst, dshift_subst_env]
  | split φ t ψ u iht ihu =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, iht, ihu, eval_subst]
  | abort => intro _ _ _ _; rfl
  | transp A φ a ihA iha =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihA, iha, extI_up_subst, dshift_subst_env]
  | hcomp A φ u a ihA ihu iha =>
    intro σ τ ρ γ
    simp only [Tm.subst, interp, ihA, ihu, iha, eval_subst, extI_up_subst, dshift_subst_env]
  | _ => intro _ _ _ _; rfl

theorem interp_dsubst (t : Tm) (τ : Nat → I) (ρ : Nat → I.M4) (γ : Nat → V) :
    interp (t.dsubst τ) ρ γ = interp t (fun i => (τ i).eval ρ) γ :=
  interp_subst t Tm.var τ ρ γ

theorem interp_inst (t a : Tm) (ρ : Nat → I.M4) (γ : Nat → V) :
    interp (t.inst a) ρ γ = interp t ρ (extE γ (interp a ρ γ)) := by
  rw [Tm.inst, interp_subst]
  congr 1
  funext n; cases n <;> rfl

theorem interp_dinst (t : Tm) (r : I) (ρ : Nat → I.M4) (γ : Nat → V) :
    interp (t.dinst r) ρ γ = interp t (extI ρ (r.eval ρ)) γ := by
  rw [Tm.dinst, interp_dsubst]
  have h : (fun i => (I.inst0 r i).eval ρ) = extI ρ (r.eval ρ) := by
    funext i; cases i <;> rfl
  rw [h]

theorem interp_dset_eq (t : Tm) {i : Nat} {d : Bool} {ρ : Nat → I.M4} (γ : Nat → V)
    (h : ρ i = (I.ofDir d).eval ρ) :
    interp (t.dset i (I.ofDir d)) ρ γ = interp t ρ γ := by
  rw [Tm.dset, interp_dsubst]
  have heq : (fun n => (if n = i then I.ofDir d else I.var n).eval ρ) = ρ := by
    funext n
    split
    · next hni => subst hni; exact h.symm
    · rfl
  rw [heq]

end LyrenSoundness.SetModel
