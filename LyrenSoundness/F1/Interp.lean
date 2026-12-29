import LyrenSoundness.F1.Rules
import LyrenSoundness.F1.Codes

/-!
# F1 set-model interpretation, substitution, and arithmetic bridge

Interprets raw F1 terms over a semantic signature `SigEnv` in `V = ZF.{5}` with Kleene `K3`
interval assignments. Proves:
- Unconditional renaming and substitution (`interp_ren`, `interp_subst`)
- Signature construction `interpSig : Sig → SigEnv` and prefix-extension invariance
- Unconditional arithmetic bridge `toNum_value`, connecting `LyrenSoundness.Numbers` directly
  to `interp`
-/

namespace LyrenSoundness.F1

open KubusCore KubusCore.Meta
open LyrenSoundness.SetModel

attribute [local instance] Classical.propDecidable

/-! ## Interval assignments, refinement, and environments -/

def extI (ρ : Nat → I.M4) (v : I.M4) : Nat → I.M4
  | 0 => v
  | n + 1 => ρ n

def extE (γ : Nat → V) (v : V) : Nat → V
  | 0 => v
  | n + 1 => γ n

/-- Push a list of values `[v_0, ..., v_{k-1}]` onto `γ` so `v_{k-1}` is at index `0`
    and `v_0` is at index `k - 1` (matching `pushTele` and `teleSub`). -/
def extList (γ : Nat → V) : List V → (Nat → V)
  | [] => γ
  | v :: vs => extList (extE γ v) vs

theorem extList_append (γ : Nat → V) (xs ys : List V) :
    extList γ (xs ++ ys) = extList (extList γ xs) ys := by
  induction xs generalizing γ with
  | nil => rfl
  | cons x xs ih => exact ih (extE γ x)

theorem extList_snoc (γ : Nat → V) (xs : List V) (v : V) :
    extList γ (xs ++ [v]) = extE (extList γ xs) v := by
  rw [extList_append]; rfl

theorem extList_lookup (γ : Nat → V) (vs : List V) (n : Nat) :
    extList γ vs n = match vs.reverse[n]? with | some v => v | none => γ (n - vs.length) := by
  induction vs generalizing γ n with
  | nil => simp [extList]
  | cons v vs ih =>
    rw [extList, ih]
    simp only [List.reverse_cons, List.length_cons]
    by_cases hlt : n < vs.length
    · have hlt' : n < vs.reverse.length := by simpa using hlt
      rw [List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt']
    · have hge : vs.reverse.length ≤ n := by simpa using Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge]
      have hnone : vs.reverse[n]? = none := List.getElem?_eq_none hge
      rw [hnone]
      cases hsub : n - vs.length with
      | zero =>
        have hlen : n - vs.reverse.length = 0 := by simpa using hsub
        rw [hlen]; rfl
      | succ k =>
        have hlen : n - vs.reverse.length = k + 1 := by simpa using hsub
        rw [hlen]
        have hsub' : n - (vs.length + 1) = k := by omega
        rw [hsub']; rfl

def RefinesVal (x y : I.M4) : Prop := x = y ∨ x = .a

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
    Refines (F1.extI ρ v) (F1.extI ρ' v') :=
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

/-! ## Semantic signature environments -/

/-- Semantic meaning of an ordinary inductive type declaration. -/
structure DataSem where
  nonRecLen : List Nat
  specOf : List V → List (V × Nat)

/-- Semantic meaning of a single declaration in a signature. -/
inductive DeclSem where
  | defVal (v : V)
  | dataVal (ds : DataSem)

/-- Environment mapping declaration indices to their semantic denotations. -/
abbrev SigEnv := Nat → Option DeclSem

/-! ## Interpretation of raw F1 terms -/

mutual

noncomputable def interp (σ : SigEnv) : Tm → (Nat → I.M4) → (Nat → V) → V
  | .var x, _, γ => γ x
  | .const k, _, _ =>
      match σ k with
      | some (.defVal v) => v
      | _ => ZF.empty
  | .univ l, _, _ => if l ≤ maxLevel then univC l else ZF.empty
  | .pi A B, ρ, γ =>
      let C := interp σ A ρ γ
      if TyCode C then piC C (fun x => interp σ B ρ (extE γ x)) else ZF.empty
  | .lam A t, ρ, γ =>
      let C := interp σ A ρ γ
      if TyCode C then lamVal (El C) (fun x => interp σ t ρ (extE γ x)) else ZF.empty
  | .app f a, ρ, γ => appVal (interp σ f ρ γ) (interp σ a ρ γ)
  | .sigma A B, ρ, γ =>
      let C := interp σ A ρ γ
      if TyCode C then sigmaC C (fun x => interp σ B ρ (extE γ x)) else ZF.empty
  | .pair a b, ρ, γ => pairVal (interp σ a ρ γ) (interp σ b ρ γ)
  | .fst p, ρ, γ => fstVal (interp σ p ρ γ)
  | .snd p, ρ, γ => sndVal (interp σ p ρ γ)
  | .path A a b, ρ, γ =>
      let C0 := interp σ A (extI ρ .zero) γ
      let Ca := interp σ A (extI ρ .a) γ
      let C1 := interp σ A (extI ρ .one) γ
      if C0 = Ca ∧ C1 = Ca ∧ TyCode Ca then
        pathC Ca (interp σ a ρ γ) (interp σ b ρ γ)
      else ZF.empty
  | .plam t, ρ, γ =>
      let v0 := interp σ t (extI ρ .zero) γ
      let va := interp σ t (extI ρ .a) γ
      let v1 := interp σ t (extI ρ .one) γ
      if v0 = va ∧ v1 = va then va else ZF.empty
  | .papp p _, ρ, γ => interp σ p ρ γ
  | .ipi A, ρ, γ =>
      let C0 := interp σ A (extI ρ .zero) γ
      let Ca := interp σ A (extI ρ .a) γ
      let C1 := interp σ A (extI ρ .one) γ
      if C0 = Ca ∧ C1 = Ca ∧ TyCode Ca then ipiC Ca else ZF.empty
  | .split φ t ψ u, ρ, γ =>
      if φ.eval ρ = .one ∧ ψ.eval ρ = .one then
        if interp σ t ρ γ = interp σ u ρ γ then interp σ t ρ γ else ZF.empty
      else if φ.eval ρ = .one then interp σ t ρ γ
      else if ψ.eval ρ = .one then interp σ u ρ γ
      else ZF.empty
  | .abort, _, _ => ZF.empty
  | .transp A _ a, ρ, γ =>
      let C0 := interp σ A (extI ρ .zero) γ
      let Ca := interp σ A (extI ρ .a) γ
      let C1 := interp σ A (extI ρ .one) γ
      let v := interp σ a ρ γ
      if C0 = Ca ∧ C1 = Ca ∧ TyCode Ca ∧ v ∈ El Ca then v else ZF.empty
  | .hcomp A φ u a, ρ, γ =>
      let C := interp σ A ρ γ
      let v := interp σ a ρ γ
      if TyCode C ∧ v ∈ El C ∧
          (φ.eval ρ = .one →
            interp σ u (extI ρ .zero) γ = v ∧
            interp σ u (extI ρ .a) γ = v ∧
            interp σ u (extI ρ .one) γ = v) then
        v
      else ZF.empty
  | .nat, _, _ => natC
  | .natLit n, _, _ => natVal n
  | .natAdd x y, ρ, γ =>
      natVal (natDecode (interp σ x ρ γ) + natDecode (interp σ y ρ γ))
  | .natMul x y, ρ, γ =>
      natVal (natDecode (interp σ x ρ γ) * natDecode (interp σ y ρ γ))
  | .natElim _ z s n, ρ, γ =>
      natElimVal (interp σ z ρ γ) (interp σ s ρ γ) (natDecode (interp σ n ρ γ))
  | .le x y, ρ, γ =>
      leC (natDecode (interp σ x ρ γ)) (natDecode (interp σ y ρ γ))
  | .leRefl _ _, _, _ => unitVal
  | .leBound _ _ _, _, _ => unitVal
  | .leAdd _ _, _, _ => unitVal
  | .leMul _ _, _, _ => unitVal
  | .leScale _ _, _, _ => unitVal
  | .leRefute _ _, _, _ => ZF.empty
  | .bool, _, _ => boolC
  | .btrue, _, _ => boolVal true
  | .bfalse, _, _ => boolVal false
  | .boolElim _ t f b, ρ, γ =>
      if interp σ b ρ γ = boolVal true then interp σ t ρ γ
      else if interp σ b ρ γ = boolVal false then interp σ f ρ γ
      else ZF.empty
  | .u32, _, _ => u32C
  | .u32Lit n, _, _ => u32Val n
  | .idTy A a b, ρ, γ =>
      let C := interp σ A ρ γ
      if TyCode C then idC C (interp σ a ρ γ) (interp σ b ρ γ) else ZF.empty
  | .idRefl _ a, ρ, γ => reflVal (interp σ a ρ γ)
  | .idElim _ _ _ d _ _, ρ, γ => interp σ d ρ γ
  | .data d ps, ρ, γ =>
      match σ d with
      | some (.dataVal ds) =>
          let pvs := interpList σ ps ρ γ
          dataC d pvs (dataEl (ds.specOf pvs))
      | _ => ZF.empty
  | .ctor d c _ args, ρ, γ =>
      match σ d with
      | some (.dataVal ds) =>
          match ds.nonRecLen[c]? with
          | some q =>
              let avs := interpList σ args ρ γ
              ctorVal c (avs.take q) (avs.drop q)
          | none => ZF.empty
      | _ => ZF.empty
  | .dataElim d ps _ ms t, ρ, γ =>
      match σ d with
      | some (.dataVal ds) =>
          dataElimVal (ds.specOf (interpList σ ps ρ γ)) (interpList σ ms ρ γ) (interp σ t ρ γ)
      | _ => ZF.empty

noncomputable def interpList (σ : SigEnv) : TmList → (Nat → I.M4) → (Nat → V) → List V
  | .tnil, _, _ => []
  | .tcons hd tl, ρ, γ => interp σ hd ρ γ :: interpList σ tl ρ γ

end

theorem interpList_append (σ : SigEnv) : ∀ (xs ys : TmList) (ρ : Nat → I.M4) (γ : Nat → V),
    interpList σ (xs.append ys) ρ γ = interpList σ xs ρ γ ++ interpList σ ys ρ γ
  | .tnil, _, _, _ => rfl
  | .tcons hd tl, ys, ρ, γ => by
    simp only [TmList.append, interpList, List.cons_append, interpList_append σ tl ys ρ γ]

theorem interpList_length (σ : SigEnv) : ∀ (xs : TmList) (ρ : Nat → I.M4) (γ : Nat → V),
    (interpList σ xs ρ γ).length = xs.length
  | .tnil, _, _ => rfl
  | .tcons _ tl, ρ, γ => by
    simp only [interpList, TmList.length, List.length_cons, interpList_length σ tl ρ γ]

theorem interpList_map (σ : SigEnv) (f : Tm → Tm) :
    ∀ (xs : TmList) (ρ : Nat → I.M4) (γ : Nat → V),
      interpList σ (xs.map f) ρ γ = (xs.toList.map fun t => interp σ (f t) ρ γ)
  | .tnil, _, _ => rfl
  | .tcons _ tl, ρ, γ => by
    simp only [TmList.map, TmList.toList, interpList, List.map_cons, interpList_map σ f tl ρ γ]

theorem interpList_eq_toList_map (σ : SigEnv) :
    ∀ (xs : TmList) (ρ : Nat → I.M4) (γ : Nat → V),
      interpList σ xs ρ γ = xs.toList.map (fun t => interp σ t ρ γ)
  | .tnil, _, _ => rfl
  | .tcons _ tl, ρ, γ => by
    simp only [TmList.toList, interpList, List.map_cons, interpList_eq_toList_map σ tl ρ γ]

theorem interp_apps (σ : SigEnv) (f : Tm) :
    ∀ (args : TmList) (ρ : Nat → I.M4) (γ : Nat → V),
      interp σ (Tm.apps f args) ρ γ = appMany (interp σ f ρ γ) (interpList σ args ρ γ)
  | .tnil, _, _ => rfl
  | .tcons a tl, ρ, γ => by
    simp only [Tm.apps, interpList, appMany_cons]
    exact interp_apps σ (.app f a) tl ρ γ

/-! ## Renaming and substitution lemmas (unconditional on raw terms) -/

private theorem extE_comp_upRen (γ : Nat → V) (r : Nat → Nat) (x : V) :
    (fun n => extE γ x (Tm.upRen r n)) = extE (fun n => γ (r n)) x := by
  funext n; cases n <;> rfl

private theorem extI_comp_upRen (ρ : Nat → I.M4) (d : Nat → Nat) (v : I.M4) :
    (fun i => extI ρ v (Tm.upRen d i)) = extI (fun i => ρ (d i)) v := by
  funext i; cases i <;> rfl

mutual

theorem interp_ren (σ : SigEnv) : ∀ (t : Tm) (r d : Nat → Nat) (ρ : Nat → I.M4) (γ : Nat → V),
    interp σ (t.ren r d) ρ γ = interp σ t (fun i => ρ (d i)) (fun n => γ (r n))
  | .var _, _, _, _, _ => rfl
  | .const _, _, _, _, _ => rfl
  | .univ _, _, _, _, _ => rfl
  | .pi A B, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ A, interp_ren σ B, extE_comp_upRen]
  | .lam A t, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ A, interp_ren σ t, extE_comp_upRen]
  | .app f a, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ f, interp_ren σ a]
  | .sigma A B, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ A, interp_ren σ B, extE_comp_upRen]
  | .pair a b, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ a, interp_ren σ b]
  | .fst p, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ p]
  | .snd p, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ p]
  | .path A a b, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ A, interp_ren σ a, interp_ren σ b, extI_comp_upRen]
  | .plam t, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ t, extI_comp_upRen]
  | .papp p _, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ p]
  | .ipi A, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ A, extI_comp_upRen]
  | .split φ t ψ u, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ t, interp_ren σ u, eval_ren]
  | .abort, _, _, _, _ => rfl
  | .transp A φ a, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ A, interp_ren σ a, extI_comp_upRen]
  | .hcomp A φ u a, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ A, interp_ren σ u, interp_ren σ a, eval_ren, extI_comp_upRen]
  | .nat, _, _, _, _ => rfl
  | .natLit _, _, _, _, _ => rfl
  | .natAdd x y, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ x, interp_ren σ y]
  | .natMul x y, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ x, interp_ren σ y]
  | .natElim P z s n, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ z, interp_ren σ s, interp_ren σ n]
  | .le x y, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ x, interp_ren σ y]
  | .leRefl _ _, _, _, _, _ => rfl
  | .leBound _ _ _, _, _, _, _ => rfl
  | .leAdd _ _, _, _, _, _ => rfl
  | .leMul _ _, _, _, _, _ => rfl
  | .leScale _ _, _, _, _, _ => rfl
  | .leRefute _ _, _, _, _, _ => rfl
  | .bool, _, _, _, _ => rfl
  | .btrue, _, _, _, _ => rfl
  | .bfalse, _, _, _, _ => rfl
  | .boolElim P t f b, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ t, interp_ren σ f, interp_ren σ b]
  | .u32, _, _, _, _ => rfl
  | .u32Lit _, _, _, _, _ => rfl
  | .idTy A a b, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ A, interp_ren σ a, interp_ren σ b]
  | .idRefl A a, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ a]
  | .idElim A a P d' b p, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interp_ren σ d']
  | .data k ps, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interpList_ren σ ps]
  | .ctor k c ps args, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interpList_ren σ args]
  | .dataElim k ps P ms t, r, d, ρ, γ => by
    simp only [Tm.ren, interp, interpList_ren σ ps, interpList_ren σ ms, interp_ren σ t]

theorem interpList_ren (σ : SigEnv) :
    ∀ (xs : TmList) (r d : Nat → Nat) (ρ : Nat → I.M4) (γ : Nat → V),
      interpList σ (Tm.renList r d xs) ρ γ =
        interpList σ xs (fun i => ρ (d i)) (fun n => γ (r n))
  | .tnil, _, _, _, _ => rfl
  | .tcons hd tl, r, d, ρ, γ => by
    simp only [Tm.renList, interpList, interp_ren σ hd, interpList_ren σ tl]

end

theorem interp_shift (σ : SigEnv) (t : Tm) (ρ : Nat → I.M4) (γ : Nat → V) (x : V) :
    interp σ t.shift ρ (extE γ x) = interp σ t ρ γ :=
  interp_ren σ t Nat.succ id ρ (extE γ x)

theorem interp_dshift (σ : SigEnv) (t : Tm) (ρ : Nat → I.M4) (γ : Nat → V) (v : I.M4) :
    interp σ t.dshift (extI ρ v) γ = interp σ t ρ γ :=
  interp_ren σ t id Nat.succ (extI ρ v) γ

private theorem extE_up_subst (σ : SigEnv) (sub : Nat → Tm) (ρ : Nat → I.M4) (γ : Nat → V) (x : V) :
    (fun n => interp σ (Tm.up sub n) ρ (extE γ x)) = extE (fun n => interp σ (sub n) ρ γ) x := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact interp_shift σ (sub n) ρ γ x

private theorem extI_up_subst (τ : Nat → I) (ρ : Nat → I.M4) (v : I.M4) :
    (fun i => (I.up τ i).eval (extI ρ v)) = extI (fun i => (τ i).eval ρ) v := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact eval_shift_extI (τ i) ρ v

private theorem dup_subst (σ : SigEnv) (sub : Nat → Tm) (ρ : Nat → I.M4) (γ : Nat → V) (v : I.M4) :
    (fun n => interp σ (Tm.dup sub n) (extI ρ v) γ) = fun n => interp σ (sub n) ρ γ := by
  funext n
  exact interp_dshift σ (sub n) ρ γ v

mutual

theorem interp_subst (σ : SigEnv) :
    ∀ (t : Tm) (sub : Nat → Tm) (τ : Nat → I) (ρ : Nat → I.M4) (γ : Nat → V),
      interp σ (t.subst sub τ) ρ γ =
        interp σ t (fun i => (τ i).eval ρ) (fun n => interp σ (sub n) ρ γ)
  | .var _, _, _, _, _ => rfl
  | .const _, _, _, _, _ => rfl
  | .univ _, _, _, _, _ => rfl
  | .pi A B, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ A, interp_subst σ B, extE_up_subst]
  | .lam A t, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ A, interp_subst σ t, extE_up_subst]
  | .app f a, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ f, interp_subst σ a]
  | .sigma A B, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ A, interp_subst σ B, extE_up_subst]
  | .pair a b, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ a, interp_subst σ b]
  | .fst p, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ p]
  | .snd p, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ p]
  | .path A a b, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ A, interp_subst σ a, interp_subst σ b,
      extI_up_subst, dup_subst]
  | .plam t, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ t, extI_up_subst, dup_subst]
  | .papp p _, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ p]
  | .ipi A, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ A, extI_up_subst, dup_subst]
  | .split φ t ψ u, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ t, interp_subst σ u, eval_subst]
  | .abort, _, _, _, _ => rfl
  | .transp A φ a, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ A, interp_subst σ a, extI_up_subst, dup_subst]
  | .hcomp A φ u a, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ A, interp_subst σ u, interp_subst σ a,
      eval_subst, extI_up_subst, dup_subst]
  | .nat, _, _, _, _ => rfl
  | .natLit _, _, _, _, _ => rfl
  | .natAdd x y, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ x, interp_subst σ y]
  | .natMul x y, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ x, interp_subst σ y]
  | .natElim P z s n, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ z, interp_subst σ s, interp_subst σ n]
  | .le x y, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ x, interp_subst σ y]
  | .leRefl _ _, _, _, _, _ => rfl
  | .leBound _ _ _, _, _, _, _ => rfl
  | .leAdd _ _, _, _, _, _ => rfl
  | .leMul _ _, _, _, _, _ => rfl
  | .leScale _ _, _, _, _, _ => rfl
  | .leRefute _ _, _, _, _, _ => rfl
  | .bool, _, _, _, _ => rfl
  | .btrue, _, _, _, _ => rfl
  | .bfalse, _, _, _, _ => rfl
  | .boolElim P t f b, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ t, interp_subst σ f, interp_subst σ b]
  | .u32, _, _, _, _ => rfl
  | .u32Lit _, _, _, _, _ => rfl
  | .idTy A a b, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ A, interp_subst σ a, interp_subst σ b]
  | .idRefl A a, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ a]
  | .idElim A a P d' b p, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interp_subst σ d']
  | .data k ps, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interpList_subst σ ps]
  | .ctor k c ps args, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interpList_subst σ args]
  | .dataElim k ps P ms t, sub, τ, ρ, γ => by
    simp only [Tm.subst, interp, interpList_subst σ ps, interpList_subst σ ms, interp_subst σ t]

theorem interpList_subst (σ : SigEnv) :
    ∀ (xs : TmList) (sub : Nat → Tm) (τ : Nat → I) (ρ : Nat → I.M4) (γ : Nat → V),
      interpList σ (Tm.substList sub τ xs) ρ γ =
        interpList σ xs (fun i => (τ i).eval ρ) (fun n => interp σ (sub n) ρ γ)
  | .tnil, _, _, _, _ => rfl
  | .tcons hd tl, sub, τ, ρ, γ => by
    simp only [Tm.substList, interpList, interp_subst σ hd, interpList_subst σ tl]

end

theorem interp_inst (σ : SigEnv) (t a : Tm) (ρ : Nat → I.M4) (γ : Nat → V) :
    interp σ (t.inst a) ρ γ = interp σ t ρ (extE γ (interp σ a ρ γ)) := by
  rw [Tm.inst, interp_subst]
  have hρ : (fun i => (I.var i).eval ρ) = ρ := rfl
  have hγ : (fun n => interp σ (Tm.inst0 a n) ρ γ) = extE γ (interp σ a ρ γ) := by
    funext n; cases n <;> rfl
  rw [hρ, hγ]

theorem interp_dinst (σ : SigEnv) (t : Tm) (r : I) (ρ : Nat → I.M4) (γ : Nat → V) :
    interp σ (t.dinst r) ρ γ = interp σ t (extI ρ (r.eval ρ)) γ := by
  rw [Tm.dinst, interp_subst]
  have hρ : (fun i => (I.inst0 r i).eval ρ) = extI ρ (r.eval ρ) := by
    funext i; cases i <;> rfl
  have hγ : (fun n => interp σ (Tm.var n) ρ γ) = γ := rfl
  rw [hρ, hγ]

theorem interp_dset_eq (σ : SigEnv) (t : Tm) (i : Nat) (d : Bool) (ρ : Nat → I.M4) (γ : Nat → V)
    (h : ρ i = (I.ofDir d).eval ρ) :
    interp σ (t.dset i (I.ofDir d)) ρ γ = interp σ t ρ γ := by
  rw [Tm.dset, interp_subst]
  have hρ : (fun j => (if j == i then I.ofDir d else I.var j).eval ρ) = ρ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [h]
    · have hne : (j == i) = false := beq_false_of_ne hj
      simp [hne, I.eval]
  have hγ : (fun n => interp σ (Tm.var n) ρ γ) = γ := rfl
  rw [hρ, hγ]

theorem interp_teleSub (σ : SigEnv) (ps : TmList) (ρ : Nat → I.M4) (γ : Nat → V) :
    (fun n => interp σ (teleSub ps n) ρ γ) = extList γ (interpList σ ps ρ γ) := by
  funext n
  rw [extList_lookup, interpList_eq_toList_map, ← List.map_reverse,
    List.length_map, TmList.length_toList]
  unfold teleSub teleSubAux
  rw [List.getElem?_map]
  cases ps.toList.reverse[n]? with
  | none => rfl
  | some a => rfl

/-! ## Telescope sets and signature interpretation -/

/-- Set of encoded argument lists `listV nr` satisfying telescope `Δ` in `(σ, ρ, γ)`. -/
noncomputable def teleSet (σ : SigEnv) (ρ : Nat → I.M4) : List Tm → (Nat → V) → V
  | [], _ => ZF.singleton ZF.empty
  | T :: Δ, γ =>
      let C := interp σ T ρ γ
      ZF.sUnion (ZF.replace (El C) (fun x =>
        ZF.replace (teleSet σ ρ Δ (extE γ x)) (fun rest => ZF.pair x rest)))

theorem mem_teleSet_nil {σ : SigEnv} {ρ : Nat → I.M4} {γ : Nat → V} {z : V} :
    z ∈ teleSet σ ρ [] γ ↔ z = listV [] :=
  ZF.mem_singleton

theorem mem_teleSet_cons {σ : SigEnv} {ρ : Nat → I.M4} {T : Tm} {Δ : List Tm} {γ : Nat → V} {z : V} :
    z ∈ teleSet σ ρ (T :: Δ) γ ↔
      ∃ x ∈ El (interp σ T ρ γ), ∃ rest ∈ teleSet σ ρ Δ (extE γ x), z = ZF.pair x rest := by
  simp only [teleSet, ZF.mem_sUnion, ZF.mem_replace]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
    obtain ⟨rest, hrest, rfl⟩ := ZF.mem_replace.1 hz
    exact ⟨x, hx, rest, hrest, rfl⟩
  · rintro ⟨x, hx, rest, hrest, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, ZF.mem_replace.2 ⟨rest, hrest, rfl⟩⟩

theorem teleSet_is_lists (σ : SigEnv) (ρ : Nat → I.M4) :
    ∀ (Δ : List Tm) (γ : Nat → V) (z : V), z ∈ teleSet σ ρ Δ γ →
      ∃ nr : List V, nr.length = Δ.length ∧ z = listV nr
  | [], _, z, hz => ⟨[], rfl, mem_teleSet_nil.1 hz⟩
  | T :: Δ, γ, z, hz => by
    obtain ⟨x, _, rest, hrest, rfl⟩ := mem_teleSet_cons.1 hz
    obtain ⟨nr, hlen, rfl⟩ := teleSet_is_lists σ ρ Δ (extE γ x) rest hrest
    exact ⟨x :: nr, by simp [hlen], rfl⟩

/-- Semantic meaning of a `DataDecl` over prefix signature `σ`. -/
noncomputable def dataSemOf (σ : SigEnv) (d : DataDecl) : DataSem where
  nonRecLen := d.ctors.map (·.nonRec.length)
  specOf ps :=
    let γ := extList (fun _ => ZF.empty) ps
    let ρ : Nat → I.M4 := fun _ => .a
    d.ctors.map (fun c => (teleSet σ ρ c.nonRec γ, c.numRec))

theorem specLists_dataSemOf (σ : SigEnv) (d : DataDecl) (ps : List V) :
    SpecLists ((dataSemOf σ d).specOf ps) := by
  intro p hp z hz
  simp only [dataSemOf, List.mem_map] at hp
  obtain ⟨c, _, rfl⟩ := hp
  obtain ⟨nr, _, rfl⟩ := teleSet_is_lists σ (fun _ => .a) c.nonRec (extList (fun _ => ZF.empty) ps) z hz
  exact ⟨nr, rfl⟩

/-- Extend a semantic signature `σ` by declaration `d` at index `k`. -/
noncomputable def extendSig (σ : SigEnv) (k : Nat) (d : Decl) : SigEnv :=
  fun i =>
    if i = k then
      some (match d with
        | .defDecl _ _ body _ => .defVal (interp σ body (fun _ => .a) (fun _ => ZF.empty))
        | .dataDecl dd => .dataVal (dataSemOf σ dd))
    else σ i

noncomputable def interpSigAux (σ : SigEnv) (idx : Nat) : List Decl → SigEnv
  | [] => σ
  | d :: rest => interpSigAux (extendSig σ idx d) (idx + 1) rest

/-- Semantic signature built sequentially from a unit `S`. -/
noncomputable def interpSig (S : Sig) : SigEnv :=
  interpSigAux (fun _ => none) 0 S

theorem interpSigAux_append (σ : SigEnv) (idx : Nat) (S₁ S₂ : List Decl) :
    interpSigAux σ idx (S₁ ++ S₂) = interpSigAux (interpSigAux σ idx S₁) (idx + S₁.length) S₂ := by
  induction S₁ generalizing σ idx with
  | nil => simp [interpSigAux]
  | cons d rest ih =>
    simp only [List.cons_append, interpSigAux, List.length_cons]
    rw [ih, show idx + 1 + rest.length = idx + (rest.length + 1) by omega]

theorem interpSig_snoc (S : Sig) (d : Decl) :
    interpSig (S ++ [d]) = extendSig (interpSig S) S.length d := by
  unfold interpSig
  rw [interpSigAux_append]
  simp [interpSigAux]

/-- `σ` extends `σ₀` on all declaration indices `< n`. -/
def SigExtends (σ₀ σ : SigEnv) (n : Nat) : Prop :=
  ∀ i < n, σ i = σ₀ i

theorem sigExtends_refl (σ : SigEnv) (n : Nat) : SigExtends σ σ n :=
  fun _ _ => rfl

theorem sigExtends_snoc (S : Sig) (d : Decl) :
    SigExtends (interpSig S) (interpSig (S ++ [d])) S.length := by
  intro i hi
  rw [interpSig_snoc]
  unfold extendSig
  rw [if_neg (Nat.ne_of_lt hi)]

theorem sigExtends_trans {σ₀ σ₁ σ₂ : SigEnv} {m n : Nat}
    (h1 : SigExtends σ₀ σ₁ m) (h2 : SigExtends σ₁ σ₂ n) (hmn : m ≤ n) :
    SigExtends σ₀ σ₂ m :=
  fun i hi => (h2 i (Nat.lt_of_lt_of_le hi hmn)).trans (h1 i hi)

/-! ## Unconditional arithmetic bridge to `LyrenSoundness.Numbers` -/

/-- Natural-number valuation induced by `(σ, ρ, γ)` on raw terms. -/
noncomputable def tmNatVal (σ : SigEnv) (ρ : Nat → I.M4) (γ : Nat → V) (t : Tm) : Nat :=
  natDecode (interp σ t ρ γ)

/-- Evaluating `Tm.toNum t` under `tmNatVal` always equals `tmNatVal t`. -/
theorem toNum_value (σ : SigEnv) (ρ : Nat → I.M4) (γ : Nat → V) :
    ∀ t : Tm, (Tm.toNum t).value (tmNatVal σ ρ γ) = tmNatVal σ ρ γ t
  | .natLit n => by simp [Tm.toNum, Num.value, tmNatVal, interp, natDecode_natVal]
  | .natAdd x y => by
    simp only [Tm.toNum, Num.value, toNum_value σ ρ γ x, toNum_value σ ρ γ y]
    simp [tmNatVal, interp, natDecode_natVal]
  | .natMul x y => by
    simp only [Tm.toNum, Num.value, toNum_value σ ρ γ x, toNum_value σ ρ γ y]
    simp [tmNatVal, interp, natDecode_natVal]
  | .var _ | .const _ | .univ _ | .pi _ _ | .lam _ _ | .app _ _ | .sigma _ _ | .pair _ _
  | .fst _ | .snd _ | .path _ _ _ | .plam _ | .papp _ _ | .ipi _ | .split _ _ _ _ | .abort
  | .transp _ _ _ | .hcomp _ _ _ _ | .nat | .natElim _ _ _ _ | .le _ _ | .leRefl _ _
  | .leBound _ _ _ | .leAdd _ _ | .leMul _ _ | .leScale _ _ | .leRefute _ _ | .bool
  | .btrue | .bfalse | .boolElim _ _ _ _ | .u32 | .u32Lit _ | .idTy _ _ _ | .idRefl _ _
  | .idElim _ _ _ _ _ _ | .data _ _ | .ctor _ _ _ _ | .dataElim _ _ _ _ _ => rfl

theorem natVal_tmNatVal {σ : SigEnv} {ρ : Nat → I.M4} {γ : Nat → V} {t : Tm}
    (ht : interp σ t ρ γ ∈ El natC) :
    natVal (tmNatVal σ ρ γ t) = interp σ t ρ γ := by
  obtain ⟨n, hn⟩ := mem_El_natC.1 ht
  rw [tmNatVal, hn, natDecode_natVal]

end LyrenSoundness.F1
