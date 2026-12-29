import LyrenSoundness.F1.Sound

/-!
# Verified F1 type checker (T2)

A fuel-bounded, derivation-producing type checker for the full F1 fragment.
Every accepted unit produces a Lean proof `WfUnit S` of well-formedness in the F1 rule system.
Combining `checkUnit_sound` (T2) with `consistent_le` (T1) yields `checker_consistent`:

  If `checkUnit fuel S` accepts a unit `S`, then no closed term in `S` proves `1 ≤ 0`.
-/

namespace LyrenSoundness.F1

open KubusCore (I maxLevel)
open KubusCore.Meta

/-! ## Checker context and result types -/

/-- A well-formed checker context bundling `Wf S Ψ Φ Γ`, `Φ.Scoped Ψ`, and the cached
    universe level of every variable in `Γ` (so `.var` inference is O(1) and fuel-free). -/
structure KCtx (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) : Type where
  wf : Wf S Ψ Φ Γ
  hΦ : Φ.Scoped Ψ
  lvls : List Nat
  hlvls : ∀ x A, Γ.lookup x = some A →
    ∃ l, lvls[x]? = some l ∧ l ≤ maxLevel ∧ HasTy S Ψ Φ Γ A (.univ l)

/-- Either a small type `A : U_l` (`l ≤ maxLevel`) or the top universe `U_maxLevel`. -/
inductive TyOrTop (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) : Tm → Type
  | small {A l} : l ≤ maxLevel → HasTy S Ψ Φ Γ A (.univ l) → TyOrTop S Ψ Φ Γ A
  | top : Wf S Ψ Φ Γ → TyOrTop S Ψ Φ Γ (.univ maxLevel)

/-- Equality between two `TyOrTop` types. -/
inductive TyEq (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) : Tm → Tm → Prop
  | refl {A} : TyOrTop S Ψ Φ Γ A → TyEq S Ψ Φ Γ A A
  | small {A B l} : l ≤ maxLevel → EqTm S Ψ Φ Γ A B (.univ l) → TyEq S Ψ Φ Γ A B

/-! ## Universe cumulativity helpers -/

theorem liftUniv {S Ψ Φ Γ A} : ∀ {l l'}, l ≤ l' → l' ≤ maxLevel →
    HasTy S Ψ Φ Γ A (.univ l) → HasTy S Ψ Φ Γ A (.univ l')
  | _, _, hle, hmax, h => by
    induction hle with
    | refl => exact h
    | @step m _ ih => exact HasTy.cumul hmax (ih (Nat.le_of_succ_le hmax))

theorem liftUnivEq {S Ψ Φ Γ A B} : ∀ {l l'}, l ≤ l' → l' ≤ maxLevel →
    EqTm S Ψ Φ Γ A B (.univ l) → EqTm S Ψ Φ Γ A B (.univ l')
  | _, _, hle, hmax, h => by
    induction hle with
    | refl => exact h
    | @step m _ ih => exact EqTm.cumul hmax (ih (Nat.le_of_succ_le hmax))

theorem TyEq.symm {S Ψ Φ Γ A B} : TyEq S Ψ Φ Γ A B → TyEq S Ψ Φ Γ B A
  | .refl h => .refl h
  | .small hl e => .small hl (.symm e)

theorem TyEq.convTy {S Ψ Φ Γ t A B} (ht : HasTy S Ψ Φ Γ t A) :
    TyEq S Ψ Φ Γ A B → HasTy S Ψ Φ Γ t B
  | .refl _ => ht
  | .small _ e => .conv ht e

theorem TyEq.convEq {S Ψ Φ Γ t u A B} (he : EqTm S Ψ Φ Γ t u A) :
    TyEq S Ψ Φ Γ A B → EqTm S Ψ Φ Γ t u B
  | .refl _ => he
  | .small _ e => .conv he e

theorem TyEq.trans {S Ψ Φ Γ A B C} :
    TyEq S Ψ Φ Γ A B → TyEq S Ψ Φ Γ B C → TyEq S Ψ Φ Γ A C
  | .refl _, h => h
  | h, .refl _ => h
  | .small hl1 e1, .small hl2 e2 =>
    let hm := Nat.max_le.2 ⟨hl1, hl2⟩
    .small hm (.trans (liftUnivEq (Nat.le_max_left _ _) hm e1)
      (liftUnivEq (Nat.le_max_right _ _) hm e2))

def TyOrTop.ofUniv {S Ψ Φ Γ} (E : KCtx S Ψ Φ Γ) {l : Nat} (hl : l ≤ maxLevel) :
    TyOrTop S Ψ Φ Γ (.univ l) :=
  if hlt : l + 1 ≤ maxLevel then .small hlt (.univ hlt E.wf)
  else
    have heq : l = maxLevel := by unfold maxLevel at *; omega
    heq ▸ .top E.wf

/-- An inferred type of `t`, together with its derivations. -/
structure Inf (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) (t : Tm) where
  ty : Tm
  hty : TyOrTop S Ψ Φ Γ ty
  htm : HasTy S Ψ Φ Γ t ty

/-- A small type `A : U_lvl` with `lvl ≤ maxLevel`. -/
structure InfTy (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) (A : Tm) where
  lvl : Nat
  hle : lvl ≤ maxLevel
  htm : HasTy S Ψ Φ Γ A (.univ lvl)

/-- A weak-head reduct `tm` of `t` at type `A`. -/
structure Red (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) (t A : Tm) where
  tm : Tm
  eq : EqTm S Ψ Φ Γ t tm A

/-- A weak-head reduct of a `TyOrTop` type `A`. -/
structure RedTy (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) (A : Tm) where
  ty : Tm
  hty : TyOrTop S Ψ Φ Γ ty
  eq : TyEq S Ψ Φ Γ A ty

/-- A sound boolean equality oracle on `nat` atoms. -/
structure NatConv (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) where
  conv : Tm → Tm → Bool
  sound : ∀ u v, conv u v = true → EqTm S Ψ Φ Γ u v .nat

/-! ## Cofibration, interval, and context helpers -/

private def allM4 : Nat → List (List I.M4)
  | 0 => [[]]
  | n + 1 =>
    let rest := allM4 n
    rest.map (.zero :: ·) ++ rest.map (.a :: ·) ++ rest.map (.b :: ·) ++ rest.map (.one :: ·)

private def listToAsg (vs : List I.M4) : Nat → I.M4 :=
  fun i => vs.getD i .zero

private theorem mem_allM4 (n : Nat) (ρ : Nat → I.M4) :
    (List.ofFn (fun i : Fin n => ρ i.val)) ∈ allM4 n := by
  induction n generalizing ρ with
  | zero => simp [allM4]
  | succ n ih =>
    have htail : List.ofFn (fun i : Fin n => ρ (i.val + 1)) ∈ allM4 n := ih (fun i => ρ (i + 1))
    have hof : List.ofFn (fun i : Fin (n + 1) => ρ i.val) =
        ρ 0 :: List.ofFn (fun i : Fin n => ρ (i.val + 1)) := List.ofFn_succ
    rw [hof]
    simp only [allM4, List.mem_append, List.mem_map]
    cases h0 : ρ 0
    · left; left; left; exact ⟨_, htail, rfl⟩
    · left; left; right; exact ⟨_, htail, rfl⟩
    · left; right; exact ⟨_, htail, rfl⟩
    · right; exact ⟨_, htail, rfl⟩

private theorem eval_of_scoped {n : Nat} {r : I} (hr : r.Scoped n) {ρ ρ' : Nat → I.M4}
    (h : ∀ i < n, ρ i = ρ' i) : r.eval ρ = r.eval ρ' := by
  induction r with
  | zero | one => rfl
  | var i => exact h i hr
  | neg _ ih => simp only [I.eval, ih hr]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp only [I.eval, ih1 hr.1, ih2 hr.2]

/-- Sound decision procedure for `I.Eq r s` (exact for `r = s` or `Ψ ≤ 4`). -/
def checkIEq {Ψ : Nat} {r s : I} (hr : r.Scoped Ψ) (hs : s.Scoped Ψ) :
    Option (PLift (I.Eq r s)) :=
  if h : r = s then some ⟨fun _ => h ▸ rfl⟩
  else if _ : Ψ ≤ 4 then
    if hall : (allM4 Ψ).all (fun vs => decide (r.eval (listToAsg vs) = s.eval (listToAsg vs))) = true then
      some ⟨fun ρ => by
        have hmem := mem_allM4 Ψ ρ
        have hok := of_decide_eq_true (List.all_eq_true.1 hall _ hmem)
        have hagree : ∀ i < Ψ, listToAsg (List.ofFn (fun j : Fin Ψ => ρ j.val)) i = ρ i := by
          intro i hi; simp [listToAsg, List.getD, hi]
        rw [← eval_of_scoped hr hagree, ← eval_of_scoped hs hagree]
        exact hok⟩
    else none
  else none

def checkIScoped (Ψ : Nat) (r : I) : Except String (PLift (r.Scoped Ψ)) :=
  if h : r.Scoped Ψ then .ok ⟨h⟩ else .error "interval expression out of scope"

def checkEntails (φ ψ : I) : Except String (PLift (I.Entails φ ψ)) :=
  if h : I.Entails φ ψ then .ok ⟨h⟩ else .error "cofibration entailment failed"

theorem scoped_shift {n : Nat} {r : I} (h : r.Scoped n) : r.shift.Scoped (n + 1) := by
  induction r with
  | zero | one => trivial
  | var i => exact Nat.succ_lt_succ h
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩

theorem cof_scoped {Ψ : Nat} {Φ φ : I} (hΦ : Φ.Scoped Ψ) (hφ : φ.Scoped Ψ) :
    (cof Φ φ).Scoped Ψ := by
  cases Φ <;> simp only [cof] <;> first | exact hφ | exact ⟨hΦ, hφ⟩

theorem ent_cof_left (Φ φ : I) : I.Entails (cof Φ φ) Φ := by
  cases Φ with
  | one => exact entails_iff.2 fun _ _ _ => rfl
  | _ => exact entails_iff.2 fun _ _ h => (meet_one_iff.1 (by simpa [cof, I.eval] using h)).1

theorem ent_cof_right (Φ φ : I) : I.Entails (cof Φ φ) φ := by
  cases Φ with
  | one => exact entails_iff.2 fun _ _ h => h
  | _ => exact entails_iff.2 fun _ _ h => (meet_one_iff.1 (by simpa [cof, I.eval] using h)).2

private theorem i_eval_shift (r : I) (ρ : Nat → I.M4) :
    r.shift.eval ρ = r.eval (fun i => ρ (i + 1)) := by
  induction r with
  | zero | one | var _ => rfl
  | neg _ ih => simp [I.shift, I.ren, I.subst, I.eval] at ih ⊢; rw [ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [I.shift, I.ren, I.subst, I.eval] at ih1 ih2 ⊢
    rw [ih1, ih2]

theorem entails_shift {φ ψ : I} (h : I.Entails φ ψ) : I.Entails φ.shift ψ.shift :=
  entails_iff.2 fun ρ hρ hφ => by
    rw [i_eval_shift] at hφ ⊢
    exact entails_iff.1 h (fun i => ρ (i + 1)) (fun i => hρ (i + 1)) hφ

private theorem i_subst_id (r : I) : r.subst I.var = r := by
  induction r with
  | zero | one | var _ => rfl
  | neg _ ih => simp [I.subst, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [I.subst, ih1, ih2]

private theorem i_subst_subst (r : I) (τ₁ τ₂ : Nat → I) :
    (r.subst τ₁).subst τ₂ = r.subst (fun k => (τ₁ k).subst τ₂) := by
  induction r with
  | zero | one | var _ => rfl
  | neg _ ih => simp [I.subst, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [I.subst, ih1, ih2]

private theorem i_subst_ren (r : I) (d : Nat → Nat) (τ : Nat → I) :
    (r.ren d).subst τ = r.subst (fun k => τ (d k)) :=
  i_subst_subst r (fun i => .var (d i)) τ

private theorem dup_comp (σ : Nat → Tm) (r : Nat → Nat) :
    (fun k => Tm.dup σ (r k)) = Tm.dup (fun k => σ (r k)) := rfl

private theorem up_var : Tm.up Tm.var = Tm.var := by
  funext n; cases n <;> rfl

private theorem dup_var : Tm.dup Tm.var = Tm.var := by
  funext n; rfl

private theorem i_up_var : I.up I.var = I.var := by
  funext n; cases n <;> rfl

private theorem up_comp_upRen (σ : Nat → Tm) (r : Nat → Nat) :
    (fun k => Tm.up σ (Tm.upRen r k)) = Tm.up (fun k => σ (r k)) := by
  funext k; cases k <;> rfl

private theorem i_up_comp_upRen (τ : Nat → I) (d : Nat → Nat) :
    (fun k => I.up τ (Tm.upRen d k)) = I.up (fun k => τ (d k)) := by
  funext k; cases k <;> rfl

mutual

private theorem tm_subst_id : ∀ (t : Tm), t.subst Tm.var I.var = t
  | .var _ | .const _ | .univ _ | .abort | .nat | .natLit _ | .bool | .btrue | .bfalse
  | .u32 | .u32Lit _ => rfl
  | .pi A B => by simp [Tm.subst, up_var, tm_subst_id A, tm_subst_id B]
  | .lam A t => by simp [Tm.subst, up_var, tm_subst_id A, tm_subst_id t]
  | .app f a => by simp [Tm.subst, tm_subst_id f, tm_subst_id a]
  | .sigma A B => by simp [Tm.subst, up_var, tm_subst_id A, tm_subst_id B]
  | .pair a b => by simp [Tm.subst, tm_subst_id a, tm_subst_id b]
  | .fst p => by simp [Tm.subst, tm_subst_id p]
  | .snd p => by simp [Tm.subst, tm_subst_id p]
  | .path A a b => by simp [Tm.subst, dup_var, i_up_var, tm_subst_id A, tm_subst_id a, tm_subst_id b]
  | .plam t => by simp [Tm.subst, dup_var, i_up_var, tm_subst_id t]
  | .papp p s => by simp [Tm.subst, tm_subst_id p, i_subst_id s]
  | .ipi A => by simp [Tm.subst, dup_var, i_up_var, tm_subst_id A]
  | .split φ t ψ u => by simp [Tm.subst, i_subst_id φ, i_subst_id ψ, tm_subst_id t, tm_subst_id u]
  | .transp A φ a => by simp [Tm.subst, dup_var, i_up_var, tm_subst_id A, i_subst_id φ, tm_subst_id a]
  | .hcomp A φ u a => by simp [Tm.subst, dup_var, i_up_var, tm_subst_id A, i_subst_id φ, tm_subst_id u, tm_subst_id a]
  | .natAdd x y => by simp [Tm.subst, tm_subst_id x, tm_subst_id y]
  | .natMul x y => by simp [Tm.subst, tm_subst_id x, tm_subst_id y]
  | .natElim P z s n => by simp [Tm.subst, tm_subst_id P, tm_subst_id z, tm_subst_id s, tm_subst_id n]
  | .le x y => by simp [Tm.subst, tm_subst_id x, tm_subst_id y]
  | .leRefl x y => by simp [Tm.subst, tm_subst_id x, tm_subst_id y]
  | .leBound x y p => by simp [Tm.subst, tm_subst_id x, tm_subst_id y, tm_subst_id p]
  | .leAdd p q => by simp [Tm.subst, tm_subst_id p, tm_subst_id q]
  | .leMul p q => by simp [Tm.subst, tm_subst_id p, tm_subst_id q]
  | .leScale n p => by simp [Tm.subst, tm_subst_id n, tm_subst_id p]
  | .leRefute p A => by simp [Tm.subst, tm_subst_id p, tm_subst_id A]
  | .boolElim P t f b => by simp [Tm.subst, tm_subst_id P, tm_subst_id t, tm_subst_id f, tm_subst_id b]
  | .idTy A a b => by simp [Tm.subst, tm_subst_id A, tm_subst_id a, tm_subst_id b]
  | .idRefl A a => by simp [Tm.subst, tm_subst_id A, tm_subst_id a]
  | .idElim A a P d b p => by
      simp [Tm.subst, tm_subst_id A, tm_subst_id a, tm_subst_id P, tm_subst_id d, tm_subst_id b, tm_subst_id p]
  | .data k ps => by simp [Tm.subst, tmlist_subst_id ps]
  | .ctor k c ps args => by simp [Tm.subst, tmlist_subst_id ps, tmlist_subst_id args]
  | .dataElim k ps P ms t => by
      simp [Tm.subst, tmlist_subst_id ps, tm_subst_id P, tmlist_subst_id ms, tm_subst_id t]

private theorem tmlist_subst_id : ∀ (xs : TmList), Tm.substList Tm.var I.var xs = xs
  | .tnil => rfl
  | .tcons hd tl => by simp [Tm.substList, tm_subst_id hd, tmlist_subst_id tl]

end

mutual

private theorem tm_subst_ren : ∀ (t : Tm) (r d : Nat → Nat) (σ : Nat → Tm) (τ : Nat → I),
    (t.ren r d).subst σ τ = t.subst (fun k => σ (r k)) (fun k => τ (d k))
  | .var _, _, _, _, _ | .const _, _, _, _, _ | .univ _, _, _, _, _ | .abort, _, _, _, _
  | .nat, _, _, _, _ | .natLit _, _, _, _, _ | .bool, _, _, _, _ | .btrue, _, _, _, _
  | .bfalse, _, _, _, _ | .u32, _, _, _, _ | .u32Lit _, _, _, _, _ => rfl
  | .pi A B, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, tm_subst_ren B, up_comp_upRen]
  | .lam A t, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, tm_subst_ren t, up_comp_upRen]
  | .app f a, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren f, tm_subst_ren a]
  | .sigma A B, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, tm_subst_ren B, up_comp_upRen]
  | .pair a b, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren a, tm_subst_ren b]
  | .fst p, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren p]
  | .snd p, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren p]
  | .path A a b, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, tm_subst_ren a, tm_subst_ren b, i_up_comp_upRen, dup_comp]
  | .plam t, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren t, i_up_comp_upRen, dup_comp]
  | .papp p s, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren p, i_subst_ren]
  | .ipi A, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, i_up_comp_upRen, dup_comp]
  | .split φ t ψ u, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, i_subst_ren, tm_subst_ren t, tm_subst_ren u]
  | .transp A φ a, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, i_subst_ren, tm_subst_ren a, i_up_comp_upRen, dup_comp]
  | .hcomp A φ u a, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, i_subst_ren, tm_subst_ren u, tm_subst_ren a, i_up_comp_upRen, dup_comp]
  | .natAdd x y, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren x, tm_subst_ren y]
  | .natMul x y, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren x, tm_subst_ren y]
  | .natElim P z s n, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren P, tm_subst_ren z, tm_subst_ren s, tm_subst_ren n]
  | .le x y, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren x, tm_subst_ren y]
  | .leRefl x y, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren x, tm_subst_ren y]
  | .leBound x y p, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren x, tm_subst_ren y, tm_subst_ren p]
  | .leAdd p q, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren p, tm_subst_ren q]
  | .leMul p q, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren p, tm_subst_ren q]
  | .leScale n p, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren n, tm_subst_ren p]
  | .leRefute p A, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren p, tm_subst_ren A]
  | .boolElim P t f b, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren P, tm_subst_ren t, tm_subst_ren f, tm_subst_ren b]
  | .idTy A a b, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, tm_subst_ren a, tm_subst_ren b]
  | .idRefl A a, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tm_subst_ren A, tm_subst_ren a]
  | .idElim A a P d' b p, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tm_subst_ren A, tm_subst_ren a, tm_subst_ren P,
        tm_subst_ren d', tm_subst_ren b, tm_subst_ren p]
  | .data k ps, r, d, σ, τ => by simp [Tm.ren, Tm.subst, tmlist_subst_ren ps]
  | .ctor k c ps args, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tmlist_subst_ren ps, tmlist_subst_ren args]
  | .dataElim k ps P ms t, r, d, σ, τ => by
      simp [Tm.ren, Tm.subst, tmlist_subst_ren ps, tm_subst_ren P, tmlist_subst_ren ms, tm_subst_ren t]

private theorem tmlist_subst_ren : ∀ (xs : TmList) (r d : Nat → Nat) (σ : Nat → Tm) (τ : Nat → I),
    Tm.substList σ τ (Tm.renList r d xs) =
      Tm.substList (fun k => σ (r k)) (fun k => τ (d k)) xs
  | .tnil, _, _, _, _ => rfl
  | .tcons hd tl, r, d, σ, τ => by
      simp [Tm.renList, Tm.substList, tm_subst_ren hd, tmlist_subst_ren tl]

end

private theorem tm_shift_inst (t a : Tm) : t.shift.inst a = t := by
  rw [Tm.inst, Tm.shift, tm_subst_ren]
  exact tm_subst_id t

private theorem tm_shift_inst_var0 (B : Tm) : (B.ren (Tm.upRen Nat.succ) id).inst (.var 0) = B := by
  rw [Tm.inst, tm_subst_ren]
  have h : (fun k => Tm.inst0 (.var 0) (Tm.upRen Nat.succ k)) = Tm.var := by
    funext k; cases k <;> rfl
  rw [h]; exact tm_subst_id B

private theorem tm_dshift_dinst_var0 (D : Tm) : (D.ren id (Tm.upRen Nat.succ)).dinst (.var 0) = D := by
  rw [Tm.dinst, tm_subst_ren]
  have h : (fun k => I.inst0 (.var 0) (Tm.upRen Nat.succ k)) = I.var := by
    funext k; cases k <;> rfl
  rw [h]; exact tm_subst_id D

private theorem tm_dshift_dinst (A : Tm) (r : I) : A.dshift.dinst r = A := by
  rw [Tm.dinst, Tm.dshift, tm_subst_ren]
  exact tm_subst_id A

private theorem hasTy_app_idMotive {S Ψ Φ Γ D a P b l'}
    (hP : HasTy S Ψ Φ Γ P (.pi D (.pi (.idTy D.shift a.shift (.var 0)) (.univ l'))))
    (hb : HasTy S Ψ Φ Γ b D) :
    HasTy S Ψ Φ Γ (.app P b) (.pi (.idTy D a b) (.univ l')) := by
  have h := HasTy.app hP hb
  have heq : (Tm.pi (.idTy D.shift a.shift (.var 0)) (.univ l')).inst b =
      Tm.pi (.idTy D a b) (.univ l') := by
    simp only [Tm.inst, Tm.subst, Tm.inst0,
      show D.shift.subst (Tm.inst0 b) I.var = D from tm_shift_inst D b,
      show a.shift.subst (Tm.inst0 b) I.var = a from tm_shift_inst a b]
  rwa [heq] at h

theorem wf_restrict {S Ψ Φ Φ' Γ} (hΦ' : Φ'.Scoped Ψ) (hent : I.Entails Φ' Φ) :
    Wf S Ψ Φ Γ → Wf S Ψ Φ' Γ
  | .nil _ => .nil hΦ'
  | .cons hA => .cons (.restrict hΦ' hent hA)

theorem wf_dshift {S Ψ Φ Γ} : Wf S Ψ Φ Γ → Wf S (Ψ + 1) Φ.shift Γ.dshift
  | .nil h => .nil (scoped_shift h)
  | .cons hA => .cons (.dwk hA)

private theorem i_ren_ren (r : I) (d1 d2 : Nat → Nat) :
    (r.ren d1).ren d2 = r.ren (fun k => d2 (d1 k)) :=
  i_subst_ren r d1 (fun i => .var (d2 i))

private theorem upRen_comp (r1 r2 : Nat → Nat) :
    (fun k => Tm.upRen r2 (Tm.upRen r1 k)) = Tm.upRen (fun k => r2 (r1 k)) := by
  funext k; cases k <;> rfl

mutual

private theorem tm_ren_ren : ∀ (t : Tm) (r1 d1 r2 d2 : Nat → Nat),
    (t.ren r1 d1).ren r2 d2 = t.ren (fun k => r2 (r1 k)) (fun k => d2 (d1 k))
  | .var _, _, _, _, _ | .const _, _, _, _, _ | .univ _, _, _, _, _ | .abort, _, _, _, _
  | .nat, _, _, _, _ | .natLit _, _, _, _, _ | .bool, _, _, _, _ | .btrue, _, _, _, _
  | .bfalse, _, _, _, _ | .u32, _, _, _, _ | .u32Lit _, _, _, _, _ => rfl
  | .pi A B, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren A, tm_ren_ren B, upRen_comp]
  | .lam A t, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren A, tm_ren_ren t, upRen_comp]
  | .app f a, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren f, tm_ren_ren a]
  | .sigma A B, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren A, tm_ren_ren B, upRen_comp]
  | .pair a b, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren a, tm_ren_ren b]
  | .fst p, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren p]
  | .snd p, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren p]
  | .path A a b, r1, d1, r2, d2 => by
      simp [Tm.ren, tm_ren_ren A, tm_ren_ren a, tm_ren_ren b, upRen_comp]
  | .plam t, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren t, upRen_comp]
  | .papp p s, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren p, i_ren_ren]
  | .ipi A, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren A, upRen_comp]
  | .split φ t ψ u, r1, d1, r2, d2 => by
      simp [Tm.ren, i_ren_ren, tm_ren_ren t, tm_ren_ren u]
  | .transp A φ a, r1, d1, r2, d2 => by
      simp [Tm.ren, tm_ren_ren A, i_ren_ren, tm_ren_ren a, upRen_comp]
  | .hcomp A φ u a, r1, d1, r2, d2 => by
      simp [Tm.ren, tm_ren_ren A, i_ren_ren, tm_ren_ren u, tm_ren_ren a, upRen_comp]
  | .natAdd x y, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren x, tm_ren_ren y]
  | .natMul x y, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren x, tm_ren_ren y]
  | .natElim P z s n, r1, d1, r2, d2 => by
      simp [Tm.ren, tm_ren_ren P, tm_ren_ren z, tm_ren_ren s, tm_ren_ren n]
  | .le x y, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren x, tm_ren_ren y]
  | .leRefl x y, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren x, tm_ren_ren y]
  | .leBound x y p, r1, d1, r2, d2 => by
      simp [Tm.ren, tm_ren_ren x, tm_ren_ren y, tm_ren_ren p]
  | .leAdd p q, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren p, tm_ren_ren q]
  | .leMul p q, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren p, tm_ren_ren q]
  | .leScale n p, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren n, tm_ren_ren p]
  | .leRefute p A, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren p, tm_ren_ren A]
  | .boolElim P t f b, r1, d1, r2, d2 => by
      simp [Tm.ren, tm_ren_ren P, tm_ren_ren t, tm_ren_ren f, tm_ren_ren b]
  | .idTy A a b, r1, d1, r2, d2 => by
      simp [Tm.ren, tm_ren_ren A, tm_ren_ren a, tm_ren_ren b]
  | .idRefl A a, r1, d1, r2, d2 => by simp [Tm.ren, tm_ren_ren A, tm_ren_ren a]
  | .idElim A a P d' b p, r1, d1, r2, d2 => by
      simp [Tm.ren, tm_ren_ren A, tm_ren_ren a, tm_ren_ren P,
        tm_ren_ren d', tm_ren_ren b, tm_ren_ren p]
  | .data k ps, r1, d1, r2, d2 => by simp [Tm.ren, tmlist_ren_ren ps]
  | .ctor k c ps args, r1, d1, r2, d2 => by
      simp [Tm.ren, tmlist_ren_ren ps, tmlist_ren_ren args]
  | .dataElim k ps P ms t, r1, d1, r2, d2 => by
      simp [Tm.ren, tmlist_ren_ren ps, tm_ren_ren P, tmlist_ren_ren ms, tm_ren_ren t]

private theorem tmlist_ren_ren : ∀ (xs : TmList) (r1 d1 r2 d2 : Nat → Nat),
    Tm.renList r2 d2 (Tm.renList r1 d1 xs) =
      Tm.renList (fun k => r2 (r1 k)) (fun k => d2 (d1 k)) xs
  | .tnil, _, _, _, _ => rfl
  | .tcons hd tl, r1, d1, r2, d2 => by
      simp [Tm.renList, tm_ren_ren hd, tmlist_ren_ren tl]

end

private theorem tm_dshift_shift (t : Tm) : t.dshift.shift = t.shift.dshift := by
  simp only [Tm.dshift, Tm.shift, tm_ren_ren]; rfl

private theorem lookup_dshift : ∀ (Γ : Ctx) (x : Nat) (A : Tm),
    Γ.dshift.lookup x = some A → ∃ B, Γ.lookup x = some B ∧ A = B.dshift
  | [], _, _, h => by cases h
  | B :: _, 0, A, h => by
    simp only [Ctx.dshift, List.map, Ctx.lookup, Option.some.injEq] at h
    exact ⟨B.shift, rfl, h.symm.trans (tm_dshift_shift B)⟩
  | _ :: Γ, x + 1, A, h => by
    simp only [Ctx.dshift, List.map, Ctx.lookup, Option.map_eq_some_iff] at h
    obtain ⟨A', hA', rfl⟩ := h
    obtain ⟨B, hB, rfl⟩ := lookup_dshift Γ x A' hA'
    exact ⟨B.shift, by simp [Ctx.lookup, hB], tm_dshift_shift B⟩

def KCtx.empty {S : Sig} : KCtx S 0 .one [] :=
  ⟨.nil trivial, trivial, [], fun _ _ h => by cases h⟩

def KCtx.ext {S Ψ Φ Γ A l} (E : KCtx S Ψ Φ Γ) (hl : l ≤ maxLevel)
    (hA : HasTy S Ψ Φ Γ A (.univ l)) : KCtx S Ψ Φ (A :: Γ) :=
  ⟨.cons hA, E.hΦ, l :: E.lvls, fun x T hx => by
    cases x with
    | zero =>
      simp only [Ctx.lookup, Option.some.injEq] at hx
      subst hx
      exact ⟨l, rfl, hl, .wk hA hA⟩
    | succ x =>
      simp only [Ctx.lookup, Option.map_eq_some_iff] at hx
      obtain ⟨T', hT', rfl⟩ := hx
      obtain ⟨l', hl', hle', hty'⟩ := E.hlvls x T' hT'
      exact ⟨l', hl', hle', .wk hty' hA⟩⟩

def KCtx.restrict {S Ψ Φ Φ' Γ} (E : KCtx S Ψ Φ Γ)
    (hΦ' : Φ'.Scoped Ψ) (hent : I.Entails Φ' Φ) : KCtx S Ψ Φ' Γ :=
  ⟨wf_restrict hΦ' hent E.wf, hΦ', E.lvls, fun x A hx => by
    obtain ⟨l, hl, hle, hty⟩ := E.hlvls x A hx
    exact ⟨l, hl, hle, .restrict hΦ' hent hty⟩⟩

def KCtx.dshift {S Ψ Φ Γ} (E : KCtx S Ψ Φ Γ) : KCtx S (Ψ + 1) Φ.shift Γ.dshift :=
  ⟨wf_dshift E.wf, scoped_shift E.hΦ, E.lvls, fun x A hx => by
    obtain ⟨B, hB, rfl⟩ := lookup_dshift Γ x A hx
    obtain ⟨l, hl, hle, hty⟩ := E.hlvls x B hB
    exact ⟨l, hl, hle, .dwk hty⟩⟩

def TyOrTop.restrict {S Ψ Φ Φ' Γ A} (hΦ' : Φ'.Scoped Ψ) (hent : I.Entails Φ' Φ) :
    TyOrTop S Ψ Φ Γ A → TyOrTop S Ψ Φ' Γ A
  | .small hl h => .small hl (.restrict hΦ' hent h)
  | .top hwf => .top (wf_restrict hΦ' hent hwf)

def splitTmList : Nat → (xs : TmList) → Option { p : TmList × TmList // p.1.append p.2 = xs }
  | 0, xs => some ⟨(.tnil, xs), rfl⟩
  | _ + 1, .tnil => none
  | k + 1, .tcons hd tl =>
    match splitTmList k tl with
    | none => none
    | some ⟨(nr, rs), h⟩ => some ⟨(.tcons hd nr, rs), by simp [TmList.append, h]⟩

/-! ## Recursion record for the checker -/

structure Ops (S : Sig) where
  infer : ∀ {Ψ Φ Γ}, KCtx S Ψ Φ Γ → (t : Tm) → Except String (Inf S Ψ Φ Γ t)
  inferTy : ∀ {Ψ Φ Γ}, KCtx S Ψ Φ Γ → (A : Tm) → Except String (InfTy S Ψ Φ Γ A)
  check : ∀ {Ψ Φ Γ}, KCtx S Ψ Φ Γ → (t A : Tm) → TyOrTop S Ψ Φ Γ A →
    Except String (PLift (HasTy S Ψ Φ Γ t A))
  whnf : ∀ {Ψ Φ Γ t A}, KCtx S Ψ Φ Γ → HasTy S Ψ Φ Γ t A →
    Except String (Red S Ψ Φ Γ t A)
  conv : ∀ {Ψ Φ Γ t u A}, KCtx S Ψ Φ Γ → TyOrTop S Ψ Φ Γ A →
    HasTy S Ψ Φ Γ t A → HasTy S Ψ Φ Γ u A →
    Except String (PLift (EqTm S Ψ Φ Γ t u A))
  convNe : ∀ {Ψ Φ Γ t u A}, KCtx S Ψ Φ Γ → TyOrTop S Ψ Φ Γ A →
    HasTy S Ψ Φ Γ t A → HasTy S Ψ Φ Γ u A →
    Except String (PLift (EqTm S Ψ Φ Γ t u A))
  convTy : ∀ {Ψ Φ Γ A B}, KCtx S Ψ Φ Γ → TyOrTop S Ψ Φ Γ A → TyOrTop S Ψ Φ Γ B →
    Except String (PLift (TyEq S Ψ Φ Γ A B))

/-! ## Shared helper operations -/

def whnfTy {S Ψ Φ Γ A} (ops : Ops S) (E : KCtx S Ψ Φ Γ) (hA : TyOrTop S Ψ Φ Γ A) :
    Except String (RedTy S Ψ Φ Γ A) :=
  match A, hA with
  | .univ _, h | .pi _ _, h | .sigma _ _, h | .path _ _ _, h | .ipi _, h
  | .nat, h | .le _ _, h | .bool, h | .u32, h | .idTy _ _ _, h | .data _ _, h =>
    return ⟨_, h, .refl h⟩
  | _, .small hl h => do
    let r ← ops.whnf E h
    return ⟨r.tm, .small hl (.eqR r.eq), .small hl r.eq⟩
  | _, .top hwf => return ⟨.univ maxLevel, .top hwf, .refl (.top hwf)⟩

/-- Normalize a `nat` term through `natAdd` and `natMul` using `ops.whnf`. -/
def nfNat {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) :
    Nat → {t : Tm} → HasTy S Ψ Φ Γ t .nat → Except String (Red S Ψ Φ Γ t .nat)
  | 0, _, h => ops.whnf E h
  | d + 1, _, h => do
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let r ← ops.whnf E h
    match r.tm, r.eq with
    | .natAdd x y, hr =>
      match ops.check E x .nat natTy, ops.check E y .nat natTy with
      | .ok ⟨hx⟩, .ok ⟨hy⟩ =>
        let rx ← nfNat ops E d hx
        let ry ← nfNat ops E d hy
        return ⟨.natAdd rx.tm ry.tm, .trans hr (.natAdd rx.eq ry.eq)⟩
      | _, _ => return ⟨_, hr⟩
    | .natMul x y, hr =>
      match ops.check E x .nat natTy, ops.check E y .nat natTy with
      | .ok ⟨hx⟩, .ok ⟨hy⟩ =>
        let rx ← nfNat ops E d hx
        let ry ← nfNat ops E d hy
        return ⟨.natMul rx.tm ry.tm, .trans hr (.natMul rx.eq ry.eq)⟩
      | _, _ => return ⟨_, hr⟩
    | _, hr => return ⟨_, hr⟩

def checkNatAtoms {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) :
    List Tm → List { a : Tm // HasTy S Ψ Φ Γ a .nat }
  | [] => []
  | a :: rest =>
    let tail := checkNatAtoms ops E rest
    match ops.check E a .nat (.small (by decide) (.nat E.wf)) with
    | .ok ⟨ha⟩ => ⟨a, ha⟩ :: tail
    | .error _ => tail

/-- Fast reflexive atom-conversion table (zero `whnf`/`conv` calls). -/
def buildNatConvRefl {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) (atoms : List Tm) :
    NatConv S Ψ Φ Γ :=
  let typed := checkNatAtoms ops E atoms.eraseDups
  { conv := fun u v => u == v && typed.any (fun a => a.1 == u)
    sound := fun u v h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨huv, hany⟩ := h
      obtain ⟨a, _, ha⟩ := List.any_eq_true.1 hany
      rw [← huv, ← beq_iff_eq.1 ha]
      exact .refl a.2 }

/-- WHNF-based atom-conversion table: reduces each atom once (linear, no `conv` recursion). -/
def buildNatConv {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) (atoms : List Tm) :
    NatConv S Ψ Φ Γ :=
  let typed := checkNatAtoms ops E atoms.eraseDups
  let reduced : List { p : Tm × Tm // EqTm S Ψ Φ Γ p.1 p.2 .nat } :=
    typed.map fun a =>
      match ops.whnf E a.2 with
      | .ok r => ⟨(a.1, r.tm), r.eq⟩
      | .error _ => ⟨(a.1, a.1), .refl a.2⟩
  let pairs : List { p : Tm × Tm // EqTm S Ψ Φ Γ p.1 p.2 .nat } :=
    reduced.flatMap fun a =>
      reduced.filterMap fun b =>
        if h : a.1.2 = b.1.2 then
          some ⟨(a.1.1, b.1.1), .trans a.2 (h ▸ EqTm.symm b.2)⟩
        else none
  { conv := fun u v => pairs.any (fun p => p.1.1 == u && p.1.2 == v)
    sound := fun u v h => by
      obtain ⟨p, _, hp⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      rcases hp with ⟨h1, h2⟩
      rw [← h1, ← h2]
      exact p.2 }

def checkTms {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) :
    (ts : TmList) → (Δ : List Tm) → Except String (PLift (HasTms S Ψ Φ Γ ts Δ))
  | .tnil, [] => return ⟨.nil E.wf⟩
  | .tcons a ts, T :: Δ => do
    let iT ← ops.inferTy E T
    let ⟨ha⟩ ← ops.check E a T (.small iT.hle iT.htm)
    let ⟨hts⟩ ← checkTms ops E ts (instTele a Δ)
    return ⟨.cons ha hts⟩
  | _, _ => .error "telescope arity mismatch"

def checkRecArgs {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) (D : Tm)
    (hD : TyOrTop S Ψ Φ Γ D) :
    (rs : TmList) → (m : Nat) → Except String (PLift (HasRecArgs S Ψ Φ Γ rs m D))
  | .tnil, 0 => return ⟨.nil E.wf⟩
  | .tcons r rs, m + 1 => do
    let ⟨hr⟩ ← ops.check E r D hD
    let ⟨hrs⟩ ← checkRecArgs ops E D hD rs m
    return ⟨.cons hr hrs⟩
  | _, _ => .error "recursive argument count mismatch"

def checkMethods {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (d : Nat) (ps : TmList) (P : Tm) :
    (ctors : List CtorDecl) → (base : Nat) → (ms : TmList) →
    Except String (PLift (HasMethods S Ψ Φ Γ d ps P ctors base ms))
  | [], _, .tnil => return ⟨.nil E.wf⟩
  | cdecl :: rest, base, .tcons m ms => do
    let mt := methodType d base ps cdecl P
    let iM ← ops.inferTy E mt
    let ⟨hm⟩ ← ops.check E m mt (.small iM.hle iM.htm)
    let ⟨hms⟩ ← checkMethods ops E d ps P rest (base + 1) ms
    return ⟨.cons hm hms⟩
  | _, _, _ => .error "eliminator method count mismatch"

def convTms {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) :
    (ts us : TmList) → (Δ : List Tm) →
    Except String (PLift (EqTms S Ψ Φ Γ ts us Δ))
  | .tnil, .tnil, [] => return ⟨.nil E.wf⟩
  | .tcons a ts, .tcons b us, T :: Δ => do
    let iT ← ops.inferTy E T
    let ⟨ha⟩ ← ops.check E a T (.small iT.hle iT.htm)
    let ⟨hb⟩ ← ops.check E b T (.small iT.hle iT.htm)
    let ⟨eab⟩ ← ops.conv E (.small iT.hle iT.htm) ha hb
    let ⟨etu⟩ ← convTms ops E ts us (instTele a Δ)
    return ⟨.cons eab etu⟩
  | _, _, _ => .error "telescope conversion arity mismatch"

def convRecArgs {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) (D : Tm)
    (hD : TyOrTop S Ψ Φ Γ D) :
    (rs rs' : TmList) → (m : Nat) →
    Except String (PLift (EqRecArgs S Ψ Φ Γ rs rs' m D))
  | .tnil, .tnil, 0 => return ⟨.nil E.wf⟩
  | .tcons r rs, .tcons r' rs', m + 1 => do
    let ⟨hr⟩ ← ops.check E r D hD
    let ⟨hr'⟩ ← ops.check E r' D hD
    let ⟨er⟩ ← ops.conv E hD hr hr'
    let ⟨ers⟩ ← convRecArgs ops E D hD rs rs' m
    return ⟨.cons er ers⟩
  | _, _, _ => .error "recursive argument conversion mismatch"

def convMethods {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (d : Nat) (ps : TmList) (P : Tm) :
    (ctors : List CtorDecl) → (base : Nat) → (ms ms' : TmList) →
    Except String (PLift (EqMethods S Ψ Φ Γ d ps P ctors base ms ms'))
  | [], _, .tnil, .tnil => return ⟨.nil E.wf⟩
  | cdecl :: rest, base, .tcons m ms, .tcons m' ms' => do
    let mt := methodType d base ps cdecl P
    let iM ← ops.inferTy E mt
    let ⟨hm⟩ ← ops.check E m mt (.small iM.hle iM.htm)
    let ⟨hm'⟩ ← ops.check E m' mt (.small iM.hle iM.htm)
    let ⟨em⟩ ← ops.conv E (.small iM.hle iM.htm) hm hm'
    let ⟨ems⟩ ← convMethods ops E d ps P rest (base + 1) ms ms'
    return ⟨.cons em ems⟩
  | _, _, _, _ => .error "method conversion mismatch"

/-- Check `A : U_l` and return `InfTy`. -/
def inferTyStep {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) (A : Tm) :
    Except String (InfTy S Ψ Φ Γ A) := do
  let inf ← ops.infer E A
  let rT ← whnfTy ops E inf.hty
  match rT.ty, rT.eq with
  | .univ l, heq =>
    if hl : l ≤ maxLevel then
      return ⟨l, hl, heq.convTy inf.htm⟩
    else
      .error "universe level exceeds maxLevel"
  | _, _ => .error "expected a type (universe)"

/-! ## Weak-head normalization (`whnfStep`) -/

private inductive CastTy (S : Sig) (Ψ : Nat) (Φ : I) (Γ : Ctx) : Tm → Tm → Prop
  | tyEq {T A} : TyEq S Ψ Φ Γ T A → CastTy S Ψ Φ Γ T A
  | cumul {l1 l2} : l1 ≤ l2 → l2 ≤ maxLevel → CastTy S Ψ Φ Γ (.univ l1) (.univ l2)

private theorem CastTy.castEq {S Ψ Φ Γ t u T A} (e : EqTm S Ψ Φ Γ t u T) :
    CastTy S Ψ Φ Γ T A → EqTm S Ψ Φ Γ t u A
  | .tyEq h => h.convEq e
  | .cumul hle hmax => liftUnivEq hle hmax e

private def mkCastEq {S Ψ Φ Γ T A} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (hT : TyOrTop S Ψ Φ Γ T) :
    Option (PLift (CastTy S Ψ Φ Γ T A)) :=
  if hEq : T = A then some ⟨hEq ▸ .tyEq (.refl hT)⟩
  else match T, A with
    | .univ l1, .univ l2 =>
      if hle : l1 ≤ l2 then
        if hmax : l2 ≤ maxLevel then some ⟨.cumul hle hmax⟩
        else none
      else none
    | _, A =>
      match ops.inferTy E A with
      | .ok iA =>
        match ops.convTy E hT (.small iA.hle iA.htm) with
        | .ok ⟨eTy⟩ => some ⟨.tyEq eTy⟩
        | .error _ => none
      | .error _ => none

private def cleanFromSum : Sum Tm → Tm
  | [] => .natLit 0
  | (p, n) :: s =>
      let term := match p, n with
        | [], n => .natLit n
        | p, 1 => Tm.fromProduct p
        | p, n => .natMul (.natLit n) (Tm.fromProduct p)
      match s with
      | [] => term
      | _ => .natAdd term (cleanFromSum s)

def whnfStep {S Ψ Φ Γ t A} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (h : HasTy S Ψ Φ Γ t A) : Except String (Red S Ψ Φ Γ t A) :=
  match t, h with
  | .const k, h =>
    match hk : S[k]? with
    | some (.defDecl ty lvl body false) =>
      if hlvl : lvl ≤ maxLevel then
        let hty : TyOrTop S Ψ Φ Γ ty := .small hlvl (.constTy hk E.wf)
        match mkCastEq ops E hty with
        | some ⟨cTy⟩ =>
          let e1 : EqTm S Ψ Φ Γ (.const k) body A := cTy.castEq (.constDelta hk E.wf)
          match ops.whnf E (.eqR e1) with
          | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
          | .error _ => .ok ⟨body, e1⟩
        | none => .ok ⟨_, .refl h⟩
      else .ok ⟨_, .refl h⟩
    | _ => .ok ⟨_, .refl h⟩
  | .app f a, h =>
    match ops.infer E f with
    | .ok infF =>
      match whnfTy ops E infF.hty with
      | .ok rPi =>
        match rPi.ty, rPi.hty, rPi.eq with
        | .pi D B, .small hl hPi, heqPi =>
          let hfPi : HasTy S Ψ Φ Γ f (.pi D B) := heqPi.convTy infF.htm
          match ops.check E a D (.small hl (.piDom hPi)) with
          | .ok ⟨ha⟩ =>
            let hBa : HasTy S Ψ Φ Γ (B.inst a) (.univ _) := .inst (.piCod hPi) ha
            match mkCastEq ops E (.small hl hBa) with
            | some ⟨cTy⟩ =>
              match ops.whnf E hfPi with
              | .ok rf =>
                let eApp : EqTm S Ψ Φ Γ (.app f a) (.app rf.tm a) A :=
                  cTy.castEq (.app rf.eq (.refl ha))
                match rf.tm, eApp with
                | .lam _ body, eApp =>
                  let eBeta : EqTm S Ψ Φ Γ (.app f a) (body.inst a) A :=
                    .trans eApp (.piBeta (.eqR eApp))
                  match ops.whnf E (.eqR eBeta) with
                  | .ok r2 => .ok ⟨r2.tm, .trans eBeta r2.eq⟩
                  | .error _ => .ok ⟨body.inst a, eBeta⟩
                | _, eApp => .ok ⟨_, eApp⟩
              | .error _ => .ok ⟨_, .refl h⟩
            | none => .ok ⟨_, .refl h⟩
          | .error _ => .ok ⟨_, .refl h⟩
        | _, _, _ => .ok ⟨_, .refl h⟩
      | .error _ => .ok ⟨_, .refl h⟩
    | .error _ => .ok ⟨_, .refl h⟩
  | .fst p, h =>
    match ops.infer E p with
    | .ok infP =>
      match whnfTy ops E infP.hty with
      | .ok rSg =>
        match rSg.ty, rSg.hty, rSg.eq with
        | .sigma D B, .small hl hSg, heqSg =>
          let hpSg : HasTy S Ψ Φ Γ p (.sigma D B) := heqSg.convTy infP.htm
          match mkCastEq ops E (.small hl (.sigmaDom hSg)) with
          | some ⟨cTy⟩ =>
            match ops.whnf E hpSg with
            | .ok rp =>
              let eFst : EqTm S Ψ Φ Γ (.fst p) (.fst rp.tm) A := cTy.castEq (.fst rp.eq)
              match rp.tm, eFst with
              | .pair a _, eFst =>
                let eBeta := EqTm.trans eFst (.fstBeta (.eqR eFst))
                match ops.whnf E (.eqR eBeta) with
                | .ok r2 => .ok ⟨r2.tm, .trans eBeta r2.eq⟩
                | .error _ => .ok ⟨a, eBeta⟩
              | _, eFst => .ok ⟨_, eFst⟩
            | .error _ => .ok ⟨_, .refl h⟩
          | none => .ok ⟨_, .refl h⟩
        | _, _, _ => .ok ⟨_, .refl h⟩
      | .error _ => .ok ⟨_, .refl h⟩
    | .error _ => .ok ⟨_, .refl h⟩
  | .snd p, h =>
    match ops.infer E p with
    | .ok infP =>
      match whnfTy ops E infP.hty with
      | .ok rSg =>
        match rSg.ty, rSg.hty, rSg.eq with
        | .sigma D B, .small hl hSg, heqSg =>
          let hpSg : HasTy S Ψ Φ Γ p (.sigma D B) := heqSg.convTy infP.htm
          let hBfst : HasTy S Ψ Φ Γ (B.inst (.fst p)) (.univ _) := .inst (.sigmaCod hSg) (.fst hpSg)
          match mkCastEq ops E (.small hl hBfst) with
          | some ⟨cTy⟩ =>
            match ops.whnf E hpSg with
            | .ok rp =>
              let eSnd : EqTm S Ψ Φ Γ (.snd p) (.snd rp.tm) A := cTy.castEq (.snd rp.eq)
              match rp.tm, eSnd with
              | .pair _ b, eSnd =>
                let eBeta := EqTm.trans eSnd (.sndBeta (.eqR eSnd))
                match ops.whnf E (.eqR eBeta) with
                | .ok r2 => .ok ⟨r2.tm, .trans eBeta r2.eq⟩
                | .error _ => .ok ⟨b, eBeta⟩
              | _, eSnd => .ok ⟨_, eSnd⟩
            | .error _ => .ok ⟨_, .refl h⟩
          | none => .ok ⟨_, .refl h⟩
        | _, _, _ => .ok ⟨_, .refl h⟩
      | .error _ => .ok ⟨_, .refl h⟩
    | .error _ => .ok ⟨_, .refl h⟩
  | .papp p r, h =>
    if hr : r.Scoped Ψ then
      match ops.infer E p with
      | .ok infP =>
        match whnfTy ops E infP.hty with
        | .ok rP =>
          match rP.ty, rP.hty, rP.eq with
          | .path D a b, .small (l := l) hl hPath, heqP =>
            let hpP : HasTy S Ψ Φ Γ p (.path D a b) := heqP.convTy infP.htm
            let hDr : HasTy S Ψ Φ Γ (D.dinst r) (.univ l) := .dinst (.pathLine hPath) hr
            match mkCastEq ops E (.small hl hDr) with
            | some ⟨cTy⟩ =>
              match r, hr, h, cTy with
              | .zero, _, _, cTy =>
                let e0 := cTy.castEq (.pathZero hpP)
                match ops.whnf E (.eqR e0) with
                | .ok r2 => .ok ⟨r2.tm, .trans e0 r2.eq⟩
                | .error _ => .ok ⟨a, e0⟩
              | .one, _, _, cTy =>
                let e1 := cTy.castEq (.pathOne hpP)
                match ops.whnf E (.eqR e1) with
                | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
                | .error _ => .ok ⟨b, e1⟩
              | r, hr, h, cTy =>
                let endStep : Option (Red S Ψ Φ Γ (.papp p r) A) :=
                  if hlt : l + 1 ≤ maxLevel then
                    let hIpiU : HasTy S Ψ Φ Γ (.ipi (.univ l)) (.univ (l + 1)) :=
                      .ipi E.wf (.univ hlt (wf_dshift E.wf))
                    let hLamD : HasTy S Ψ Φ Γ (.plam D) (.ipi (.univ l)) :=
                      .ilam hIpiU (.pathLine hPath)
                    match checkIEq hr (s := .zero) trivial with
                    | some ⟨heq0⟩ =>
                      let eIapp : EqTm S Ψ Φ Γ (.papp (.plam D) .zero) (.papp (.plam D) r) (.univ l) :=
                        .iapp (.refl hLamD) trivial hr (fun ρ => (heq0 ρ).symm)
                      let eD : EqTm S Ψ Φ Γ (D.dinst .zero) (D.dinst r) (.univ l) :=
                        .trans (.symm (.pathBeta (.eqL eIapp))) (.trans eIapp (.pathBeta (.eqR eIapp)))
                      let e0 : EqTm S Ψ Φ Γ (.papp p r) a A :=
                        .trans (cTy.castEq (.papp (r' := .zero) (.refl hpP) hr trivial heq0))
                          (cTy.castEq (.conv (.pathZero hpP) eD))
                      some ⟨a, e0⟩
                    | none =>
                      match checkIEq hr (s := .one) trivial with
                      | some ⟨heq1⟩ =>
                        let eIapp : EqTm S Ψ Φ Γ (.papp (.plam D) .one) (.papp (.plam D) r) (.univ l) :=
                          .iapp (.refl hLamD) trivial hr (fun ρ => (heq1 ρ).symm)
                        let eD : EqTm S Ψ Φ Γ (D.dinst .one) (D.dinst r) (.univ l) :=
                          .trans (.symm (.pathBeta (.eqL eIapp))) (.trans eIapp (.pathBeta (.eqR eIapp)))
                        let e1 : EqTm S Ψ Φ Γ (.papp p r) b A :=
                          .trans (cTy.castEq (.papp (r' := .one) (.refl hpP) hr trivial heq1))
                            (cTy.castEq (.conv (.pathOne hpP) eD))
                        some ⟨b, e1⟩
                      | none => none
                  else none
                match endStep with
                | some rEnd =>
                  match ops.whnf E (.eqR rEnd.eq) with
                  | .ok r2 => .ok ⟨r2.tm, .trans rEnd.eq r2.eq⟩
                  | .error _ => .ok rEnd
                | none =>
                  match ops.whnf E hpP with
                  | .ok rp =>
                    let ePapp := cTy.castEq (.papp rp.eq hr hr (I_eq_refl r))
                    match rp.tm, ePapp with
                    | .plam body, ePapp =>
                      let eBeta := EqTm.trans ePapp (.pathBeta (.eqR ePapp))
                      match ops.whnf E (.eqR eBeta) with
                      | .ok r2 => .ok ⟨r2.tm, .trans eBeta r2.eq⟩
                      | .error _ => .ok ⟨body.dinst r, eBeta⟩
                    | _, ePapp => .ok ⟨_, ePapp⟩
                  | .error _ => .ok ⟨_, .refl h⟩
            | none => .ok ⟨_, .refl h⟩
          | .ipi D, .small hl hIpi, heqI =>
            let hpI : HasTy S Ψ Φ Γ p (.ipi D) := heqI.convTy infP.htm
            let hDr : HasTy S Ψ Φ Γ (D.dinst r) (.univ _) := .dinst (.ipiBody hIpi) hr
            match mkCastEq ops E (.small hl hDr) with
            | some ⟨cTy⟩ =>
              match ops.whnf E hpI with
              | .ok rp =>
                let eIapp := cTy.castEq (.iapp rp.eq hr hr (I_eq_refl r))
                match rp.tm, eIapp with
                | .plam body, eIapp =>
                  let eBeta := EqTm.trans eIapp (.pathBeta (.eqR eIapp))
                  match ops.whnf E (.eqR eBeta) with
                  | .ok r2 => .ok ⟨r2.tm, .trans eBeta r2.eq⟩
                  | .error _ => .ok ⟨body.dinst r, eBeta⟩
                | _, eIapp => .ok ⟨_, eIapp⟩
              | .error _ => .ok ⟨_, .refl h⟩
            | none => .ok ⟨_, .refl h⟩
          | _, _, _ => .ok ⟨_, .refl h⟩
        | .error _ => .ok ⟨_, .refl h⟩
      | .error _ => .ok ⟨_, .refl h⟩
    else .ok ⟨_, .refl h⟩
  | .split φ t ψ u, h =>
    if hφ : I.Entails Φ φ then
      let e := EqTm.splitL hφ h
      match ops.whnf E (.eqR e) with
      | .ok r2 => .ok ⟨r2.tm, .trans e r2.eq⟩
      | .error _ => .ok ⟨t, e⟩
    else if hψ : I.Entails Φ ψ then
      let e := EqTm.splitR hψ h
      match ops.whnf E (.eqR e) with
      | .ok r2 => .ok ⟨r2.tm, .trans e r2.eq⟩
      | .error _ => .ok ⟨u, e⟩
    else .ok ⟨_, .refl h⟩
  | .transp B φ a, h =>
    if hφ : I.Entails Φ φ then
      let e := EqTm.transpFace hφ h
      match ops.whnf E (.eqR e) with
      | .ok r2 => .ok ⟨r2.tm, .trans e r2.eq⟩
      | .error _ => .ok ⟨a, e⟩
    else
      let step : Option (Red S Ψ Φ Γ (.transp B φ a) A) :=
        match B, h with
        | .univ _, h => some ⟨a, .transpU h⟩
        | .pi D C, h => some ⟨Tm.transpPi D C φ a, .transpPi h⟩
        | .sigma D C, h => some ⟨Tm.transpSigma D C φ a, .transpSigma h⟩
        | .path D x y, h => some ⟨Tm.transpPath D x y φ a, .transpPath h⟩
        | .ipi D, h => some ⟨Tm.transpIPi D φ a, .transpIPi h⟩
        | .nat, h => some ⟨a, .transpNat h⟩
        | .le _ _, h => some ⟨a, .transpLe h⟩
        | .bool, h => some ⟨a, .transpBool h⟩
        | .u32, h => some ⟨a, .transpU32 h⟩
        | .idTy _ _ _, h => some ⟨a, .transpId h⟩
        | .data _ _, h => some ⟨a, .transpData h⟩
        | _, _ => none
      match step with
      | some r1 =>
        match ops.whnf E (.eqR r1.eq) with
        | .ok r2 => .ok ⟨r2.tm, .trans r1.eq r2.eq⟩
        | .error _ => .ok r1
      | none => .ok ⟨_, .refl h⟩
  | .hcomp B φ u a, h =>
    if hφ : I.Entails Φ φ then
      let e := EqTm.hcompFace hφ h
      match ops.whnf E (.eqR e) with
      | .ok r2 => .ok ⟨r2.tm, .trans e r2.eq⟩
      | .error _ => .ok ⟨u.dinst .one, e⟩
    else
      let step : Option (Red S Ψ Φ Γ (.hcomp B φ u a) A) :=
        match B, h with
        | .pi D C, h => some ⟨Tm.hcompPi D C φ u a, .hcompPi h⟩
        | .sigma D C, h => some ⟨Tm.hcompSigma D C φ u a, .hcompSigma h⟩
        | .path D x y, h => some ⟨Tm.hcompPath D x y φ u a, .hcompPath h⟩
        | .ipi D, h => some ⟨Tm.hcompIPi D φ u a, .hcompIPi h⟩
        | .nat, h => some ⟨a, .hcompNat h⟩
        | .le _ _, h => some ⟨a, .hcompLe h⟩
        | .bool, h => some ⟨a, .hcompBool h⟩
        | .u32, h => some ⟨a, .hcompU32 h⟩
        | .idTy _ _ _, h => some ⟨a, .hcompId h⟩
        | .data _ _, h => some ⟨a, .hcompData h⟩
        | _, _ => none
      match step with
      | some r1 =>
        match ops.whnf E (.eqR r1.eq) with
        | .ok r2 => .ok ⟨r2.tm, .trans r1.eq r2.eq⟩
        | .error _ => .ok r1
      | none => .ok ⟨_, .refl h⟩
  | .natElim P z s n, h =>
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    match ops.infer E P, ops.check E n .nat natTy with
    | .ok infP, .ok ⟨hn⟩ =>
      match whnfTy ops E infP.hty with
      | .ok rP =>
        match rP.ty, rP.eq with
        | .pi .nat (.univ l), heqP =>
          if hl : l ≤ maxLevel then
            let hP : HasTy S Ψ Φ Γ P (.pi .nat (.univ l)) := heqP.convTy infP.htm
            let hPz : HasTy S Ψ Φ Γ (.app P (.natLit 0)) (.univ l) := .app hP (.natLit 0 E.wf)
            let hPshift : HasTy S Ψ Φ (.nat :: Γ) (.app P.shift (.var 0)) (.univ l) :=
              .app (.wk hP (.nat E.wf)) (.var (.cons (.nat E.wf)) rfl)
            let hPss : HasTy S Ψ Φ (.app P.shift (.var 0) :: .nat :: Γ)
                (.app P.shift.shift (.natAdd (.var 1) (.natLit 1))) (.univ l) :=
              .app (.wk (.wk hP (.nat E.wf)) hPshift)
                (.natAdd (.var (.cons hPshift) rfl) (.natLit 1 (.cons hPshift)))
            let sTy := Tm.pi .nat (.pi (.app P.shift (.var 0))
              (.app P.shift.shift (.natAdd (.var 1) (.natLit 1))))
            let hsTy : HasTy S Ψ Φ Γ sTy (.univ l) :=
              .pi (liftUniv (Nat.zero_le l) hl (.nat E.wf)) (.pi hPshift hPss)
            match ops.check E z (.app P (.natLit 0)) (.small hl hPz),
                  ops.check E s sTy (.small hl hsTy) with
            | .ok ⟨hz⟩, .ok ⟨hs⟩ =>
              let hPn : HasTy S Ψ Φ Γ (.app P n) (.univ l) := .app hP hn
              let eConv? : Option (PLift (TyEq S Ψ Φ Γ (.app P n) A)) :=
                if hEq : Tm.app P n = A then some ⟨hEq ▸ .refl (.small hl hPn)⟩
                else match ops.inferTy E A with
                  | .ok iA => match ops.convTy E (.small hl hPn) (.small iA.hle iA.htm) with
                    | .ok r => some r | .error _ => none
                  | .error _ => none
              match eConv? with
              | some ⟨eTy⟩ =>
                match ops.whnf E hn with
                | .ok rn =>
                  let eCong : EqTm S Ψ Φ Γ (.natElim P z s n) (.natElim P z s rn.tm) A :=
                    eTy.convEq (.natElim (.refl hP) (.refl hz) (.refl hs) rn.eq)
                  match rn.tm, rn.eq, eCong with
                  | .natLit 0, _, eCong =>
                    let e1 := EqTm.trans eCong (.natElimZero (.eqR eCong))
                    match ops.whnf E (.eqR e1) with
                    | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
                    | .error _ => .ok ⟨z, e1⟩
                  | .natLit (k + 1), _, eCong =>
                    let e1 := EqTm.trans eCong (.natElimLitSucc (.eqR eCong))
                    match ops.whnf E (.eqR e1) with
                    | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
                    | .error _ => .ok ⟨_, e1⟩
                  | .natAdd m (.natLit 1), _, eCong =>
                    match ops.check E m .nat natTy with
                    | .ok ⟨hm⟩ =>
                      let e1 := EqTm.trans eCong (.natElimSucc hm (.eqR eCong))
                      match ops.whnf E (.eqR e1) with
                      | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
                      | .error _ => .ok ⟨_, e1⟩
                    | .error _ => .ok ⟨_, eCong⟩
                  | n', hrnEq, eCong =>
                    -- Lyren's `recur` rule: peel a unit from the trailing numeral of `normal n'`.
                    let (rest, k) := LyrenSoundness.split (normal (· == ·) (Tm.toNum n'))
                    match rest, k with
                    | _, 0 => .ok ⟨_, eCong⟩
                    | [], k + 1 =>
                      let hn' : HasTy S Ψ Φ Γ n' .nat := .eqR hrnEq
                      let hnStep : HasTy S Ψ Φ Γ (.natLit (k + 1)) .nat := .natLit (k + 1) E.wf
                      let nc := buildNatConv ops E (Tm.numAtoms (Tm.toNum n'))
                      if hsame : sameNumber nc.conv (Tm.toNum n') (Tm.toNum (.natLit (k + 1))) = true then
                        let eNum : EqTm S Ψ Φ Γ n (.natLit (k + 1)) .nat :=
                          .trans hrnEq (.natConv nc.conv nc.sound hn' hnStep hsame)
                        let eStep : EqTm S Ψ Φ Γ (.natElim P z s n) (.natElim P z s (.natLit (k + 1))) A :=
                          eTy.convEq (.natElim (.refl hP) (.refl hz) (.refl hs) eNum)
                        let e1 := EqTm.trans eStep (.natElimLitSucc (.eqR eStep))
                        match ops.whnf E (.eqR e1) with
                        | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
                        | .error _ => .ok ⟨_, e1⟩
                      else .ok ⟨_, eCong⟩
                    | rest, k + 1 =>
                      let base := match k with
                        | 0 => cleanFromSum rest
                        | k' + 1 => .natAdd (cleanFromSum rest) (.natLit (k' + 1))
                      let nStep := Tm.natAdd base (.natLit 1)
                      let hn' : HasTy S Ψ Φ Γ n' .nat := .eqR hrnEq
                      match ops.check E base .nat natTy with
                      | .ok ⟨hbase⟩ =>
                        let hnStep : HasTy S Ψ Φ Γ nStep .nat := .natAdd hbase (.natLit 1 E.wf)
                        let nc := buildNatConvRefl ops E
                          (Tm.numAtoms (Tm.toNum n') ++ Tm.numAtoms (Tm.toNum nStep))
                        if hsame : sameNumber nc.conv (Tm.toNum n') (Tm.toNum nStep) = true then
                          let eNum : EqTm S Ψ Φ Γ n nStep .nat :=
                            .trans hrnEq (.natConv nc.conv nc.sound hn' hnStep hsame)
                          let eStep := eTy.convEq (.natElim (.refl hP) (.refl hz) (.refl hs) eNum)
                          let e1 := EqTm.trans eStep (.natElimSucc hbase (.eqR eStep))
                          match ops.whnf E (.eqR e1) with
                          | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
                          | .error _ => .ok ⟨_, e1⟩
                        else .ok ⟨_, eCong⟩
                      | .error _ => .ok ⟨_, eCong⟩
                | .error _ => .ok ⟨_, .refl h⟩
              | none => .ok ⟨_, .refl h⟩
            | _, _ => .ok ⟨_, .refl h⟩
          else .ok ⟨_, .refl h⟩
        | _, _ => .ok ⟨_, .refl h⟩
      | .error _ => .ok ⟨_, .refl h⟩
    | _, _ => .ok ⟨_, .refl h⟩
  | .boolElim P t f b, h =>
    let boolTy : TyOrTop S Ψ Φ Γ .bool := .small (by decide) (.bool E.wf)
    match ops.infer E P, ops.check E b .bool boolTy with
    | .ok infP, .ok ⟨hb⟩ =>
      match whnfTy ops E infP.hty with
      | .ok rP =>
        match rP.ty, rP.eq with
        | .pi .bool (.univ l), heqP =>
          if hl : l ≤ maxLevel then
            let hP : HasTy S Ψ Φ Γ P (.pi .bool (.univ l)) := heqP.convTy infP.htm
            match ops.check E t (.app P .btrue) (.small hl (.app hP (.btrue E.wf))),
                  ops.check E f (.app P .bfalse) (.small hl (.app hP (.bfalse E.wf))) with
            | .ok ⟨ht⟩, .ok ⟨hf⟩ =>
              let hPb : HasTy S Ψ Φ Γ (.app P b) (.univ l) := .app hP hb
              let eConv? : Option (PLift (TyEq S Ψ Φ Γ (.app P b) A)) :=
                if hEq : Tm.app P b = A then some ⟨hEq ▸ .refl (.small hl hPb)⟩
                else match ops.inferTy E A with
                  | .ok iA => match ops.convTy E (.small hl hPb) (.small iA.hle iA.htm) with
                    | .ok r => some r | .error _ => none
                  | .error _ => none
              match eConv? with
              | some ⟨eTy⟩ =>
                match ops.whnf E hb with
                | .ok rb =>
                  let eCong := eTy.convEq (.boolElim (.refl hP) (.refl ht) (.refl hf) rb.eq)
                  match rb.tm, eCong with
                  | .btrue, eCong =>
                    let e1 := EqTm.trans eCong (.boolElimTrue (.eqR eCong))
                    match ops.whnf E (.eqR e1) with
                    | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
                    | .error _ => .ok ⟨t, e1⟩
                  | .bfalse, eCong =>
                    let e1 := EqTm.trans eCong (.boolElimFalse (.eqR eCong))
                    match ops.whnf E (.eqR e1) with
                    | .ok r2 => .ok ⟨r2.tm, .trans e1 r2.eq⟩
                    | .error _ => .ok ⟨f, e1⟩
                  | _, eCong => .ok ⟨_, eCong⟩
                | .error _ => .ok ⟨_, .refl h⟩
              | none => .ok ⟨_, .refl h⟩
            | _, _ => .ok ⟨_, .refl h⟩
          else .ok ⟨_, .refl h⟩
        | _, _ => .ok ⟨_, .refl h⟩
      | .error _ => .ok ⟨_, .refl h⟩
    | _, _ => .ok ⟨_, .refl h⟩
  | .idElim D a P d b p, h =>
    match ops.inferTy E D with
    | .ok iD =>
      let hDTy : TyOrTop S Ψ Φ Γ D := .small iD.hle iD.htm
      match ops.check E a D hDTy, ops.check E b D hDTy with
      | .ok ⟨ha⟩, .ok ⟨hb⟩ =>
        let hId : HasTy S Ψ Φ Γ (.idTy D a b) (.univ iD.lvl) := .idTy iD.htm ha hb
        match ops.check E p (.idTy D a b) (.small iD.hle hId), ops.infer E P with
        | .ok ⟨hp⟩, .ok infP =>
          match whnfTy ops E infP.hty with
          | .ok rP =>
            match rP.ty with
            | .pi _ (.pi (.idTy _ _ (.var 0)) (.univ l')) =>
              if hl' : l' ≤ maxLevel then
                let pTyExpected := Tm.pi D (.pi (.idTy D.shift a.shift (.var 0)) (.univ l'))
                match ops.inferTy E pTyExpected with
                | .ok iPTy =>
                  match ops.convTy E (.small iPTy.hle iPTy.htm) rP.hty with
                  | .ok ⟨ePTy⟩ =>
                    let hP : HasTy S Ψ Φ Γ P pTyExpected :=
                      ePTy.symm.convTy (rP.eq.convTy infP.htm)
                    let hPaa : HasTy S Ψ Φ Γ (.app (.app P a) (.idRefl D a)) (.univ l') :=
                      .app (hasTy_app_idMotive hP ha) (.idRefl iD.htm ha)
                    match ops.check E d (.app (.app P a) (.idRefl D a)) (.small hl' hPaa) with
                    | .ok ⟨hd⟩ =>
                      let hPbp : HasTy S Ψ Φ Γ (.app (.app P b) p) (.univ l') :=
                        .app (hasTy_app_idMotive hP hb) hp
                      let eConv? : Option (PLift (TyEq S Ψ Φ Γ (.app (.app P b) p) A)) :=
                        if hEq : Tm.app (.app P b) p = A then some ⟨hEq ▸ .refl (.small hl' hPbp)⟩
                        else match ops.inferTy E A with
                          | .ok iA => match ops.convTy E (.small hl' hPbp) (.small iA.hle iA.htm) with
                            | .ok r => some r | .error _ => none
                          | .error _ => none
                      match eConv? with
                      | some ⟨eTy⟩ =>
                        match ops.whnf E hp with
                        | .ok rp =>
                          match rp.tm, rp.eq with
                          | .idRefl D0 a0, erp =>
                            match ops.conv E hDTy hb ha with
                            | .ok ⟨eba⟩ =>
                              let hp' : HasTy S Ψ Φ Γ (.idRefl D a) (.idTy D a a) :=
                                .idRefl iD.htm ha
                              let hp'' : HasTy S Ψ Φ Γ (.idRefl D a) (.idTy D a b) :=
                                .conv hp' (.idTy (.refl iD.htm) (.refl ha) (.symm eba))
                              match ops.conv E (.small iD.hle hId) hp hp'' with
                              | .ok ⟨epRefl⟩ =>
                                let e1 : EqTm S Ψ Φ Γ (.idElim D a P d b p)
                                    (.idElim D a P d a (.idRefl D a)) A :=
                                  eTy.convEq (.idElim (.refl iD.htm) (.refl ha) (.refl hP)
                                    (.refl hd) eba epRefl)
                                let eBeta := EqTm.trans e1 (.idBeta (.eqR e1))
                                match ops.whnf E (.eqR eBeta) with
                                | .ok r2 => .ok ⟨r2.tm, .trans eBeta r2.eq⟩
                                | .error _ => .ok ⟨d, eBeta⟩
                              | .error _ => .ok ⟨_, .refl h⟩
                            | .error _ => .ok ⟨_, .refl h⟩
                          | _, _ => .ok ⟨_, .refl h⟩
                        | .error _ => .ok ⟨_, .refl h⟩
                      | none => .ok ⟨_, .refl h⟩
                    | .error _ => .ok ⟨_, .refl h⟩
                  | .error _ => .ok ⟨_, .refl h⟩
                | .error _ => .ok ⟨_, .refl h⟩
              else .ok ⟨_, .refl h⟩
            | _ => .ok ⟨_, .refl h⟩
          | .error _ => .ok ⟨_, .refl h⟩
        | _, _ => .ok ⟨_, .refl h⟩
      | _, _ => .ok ⟨_, .refl h⟩
    | .error _ => .ok ⟨_, .refl h⟩
  | .dataElim d ps P ms t, h =>
    match hd : S[d]? with
    | some (.dataDecl decl) =>
      if hdl : decl.level ≤ maxLevel then
        match checkTms ops E ps decl.params with
        | .ok ⟨hps⟩ =>
          let hD : HasTy S Ψ Φ Γ (.data d ps) (.univ decl.level) := .data hd hps
          match ops.infer E P, ops.check E t (.data d ps) (.small hdl hD) with
          | .ok infP, .ok ⟨ht⟩ =>
            match whnfTy ops E infP.hty with
            | .ok rP =>
              match rP.ty with
              | .pi _ (.univ l) =>
                if hl : l ≤ maxLevel then
                  let pTyExpected := Tm.pi (.data d ps) (.univ l)
                  match ops.inferTy E pTyExpected with
                  | .ok iPTy =>
                    match ops.convTy E (.small iPTy.hle iPTy.htm) rP.hty with
                    | .ok ⟨ePTy⟩ =>
                      let hP : HasTy S Ψ Φ Γ P pTyExpected :=
                        ePTy.symm.convTy (rP.eq.convTy infP.htm)
                      match checkMethods ops E d ps P decl.ctors 0 ms with
                      | .ok ⟨hms⟩ =>
                        let hPt : HasTy S Ψ Φ Γ (.app P t) (.univ l) := .app hP ht
                        let eConv? : Option (PLift (TyEq S Ψ Φ Γ (.app P t) A)) :=
                          if hEq : Tm.app P t = A then some ⟨hEq ▸ .refl (.small hl hPt)⟩
                          else match ops.inferTy E A with
                            | .ok iA => match ops.convTy E (.small hl hPt) (.small iA.hle iA.htm) with
                              | .ok r => some r | .error _ => none
                            | .error _ => none
                        match eConv? with
                        | some ⟨eTy⟩ =>
                          match ops.whnf E ht with
                          | .ok rt =>
                            let eCong := eTy.convEq (.dataElim hd (eqTms_refl hps) (.refl hP)
                              (eqMethods_refl hms) rt.eq)
                            match rt.tm, eCong with
                            | .ctor d' c ps' args, eCong =>
                              if hdEq : d' = d then
                                if hpsEq : ps' = ps then
                                  match hc : decl.ctors[c]?, hmc : ms.get? c with
                                  | some cdecl, some mc =>
                                    have eCong' : EqTm S Ψ Φ Γ (.dataElim d ps P ms t)
                                        (.dataElim d ps P ms (.ctor d c ps args)) A := by
                                      subst hdEq; subst hpsEq; exact eCong
                                    let eBeta := EqTm.trans eCong' (.dataBeta hd hc hmc (.eqR eCong'))
                                    match ops.whnf E (.eqR eBeta) with
                                    | .ok r2 => .ok ⟨r2.tm, .trans eBeta r2.eq⟩
                                    | .error _ => .ok ⟨_, eBeta⟩
                                  | _, _ => .ok ⟨_, eCong⟩
                                else .ok ⟨_, eCong⟩
                              else .ok ⟨_, eCong⟩
                            | _, eCong => .ok ⟨_, eCong⟩
                          | .error _ => .ok ⟨_, .refl h⟩
                        | none => .ok ⟨_, .refl h⟩
                      | .error _ => .ok ⟨_, .refl h⟩
                    | .error _ => .ok ⟨_, .refl h⟩
                  | .error _ => .ok ⟨_, .refl h⟩
                else .ok ⟨_, .refl h⟩
              | _ => .ok ⟨_, .refl h⟩
            | .error _ => .ok ⟨_, .refl h⟩
          | _, _ => .ok ⟨_, .refl h⟩
        | .error _ => .ok ⟨_, .refl h⟩
      else .ok ⟨_, .refl h⟩
    | _ => .ok ⟨_, .refl h⟩
  | _, h => .ok ⟨_, .refl h⟩
where
  eqTms_refl {S Ψ Φ Γ ts Δ} : HasTms S Ψ Φ Γ ts Δ → EqTms S Ψ Φ Γ ts ts Δ
    | .nil hwf => .nil hwf
    | .cons ha hts => .cons (.refl ha) (eqTms_refl hts)
  eqMethods_refl {S Ψ Φ Γ d ps P ctors base ms} :
      HasMethods S Ψ Φ Γ d ps P ctors base ms → EqMethods S Ψ Φ Γ d ps P ctors base ms ms
    | .nil hwf => .nil hwf
    | .cons hm hms => .cons (.refl hm) (eqMethods_refl hms)

/-! ## Conversion (`convStep`, `convNeStep`, `convTyStep`) -/

private def castEqTo {S Ψ Φ Γ T A} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (hT : TyOrTop S Ψ Φ Γ T) (hA : TyOrTop S Ψ Φ Γ A) :
    Except String (PLift (CastTy S Ψ Φ Γ T A)) :=
  match T, A with
  | .univ l1, .univ l2 =>
    if hle : l1 ≤ l2 then
      if hmax : l2 ≤ maxLevel then .ok ⟨.cumul hle hmax⟩
      else .error "universe level exceeds maxLevel"
    else .error "universe level mismatch"
  | _, _ => do
    let ⟨eTy⟩ ← ops.convTy E hT hA
    return ⟨.tyEq eTy⟩

/-- Structural comparison of neutral and canonical terms after WHNF. -/
def convStruct {S Ψ Φ Γ A} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (hA : TyOrTop S Ψ Φ Γ A) {t u : Tm}
    (ht : HasTy S Ψ Φ Γ t A) (hu : HasTy S Ψ Φ Γ u A) :
    Except String (PLift (EqTm S Ψ Φ Γ t u A)) := do
  if hEq : t = u then return ⟨hEq ▸ .refl ht⟩
  match t, u with
  | .univ l1, .univ l2 =>
    if h : l1 = l2 then return ⟨by subst h; exact .refl ht⟩
    else .error "universe level mismatch"
  | .pi A1 B1, .pi A2 B2 =>
    match A, hA, ht, hu with
    | .univ l, _, h1, h2 =>
      if hl : l ≤ maxLevel then
        let hUl := TyOrTop.ofUniv E hl
        let hA1 := HasTy.piDom h1
        let hA2 := HasTy.piDom h2
        let ⟨eA⟩ ← ops.conv E hUl hA1 hA2
        let E1 := E.ext hl hA1
        let hUl1 := TyOrTop.ofUniv E1 hl
        let hB1 := HasTy.piCod h1
        let hB2 := HasTy.ctxConv (HasTy.piCod h2) (.symm eA)
        let ⟨eB⟩ ← ops.conv E1 hUl1 hB1 hB2
        return ⟨.pi eA eB⟩
      else .error "pi conversion: level overflow"
    | _, _, _, _ => .error "pi conversion outside universe"
  | .sigma A1 B1, .sigma A2 B2 =>
    match A, hA, ht, hu with
    | .univ l, _, h1, h2 =>
      if hl : l ≤ maxLevel then
        let hUl := TyOrTop.ofUniv E hl
        let hA1 := HasTy.sigmaDom h1
        let hA2 := HasTy.sigmaDom h2
        let ⟨eA⟩ ← ops.conv E hUl hA1 hA2
        let E1 := E.ext hl hA1
        let hUl1 := TyOrTop.ofUniv E1 hl
        let hB1 := HasTy.sigmaCod h1
        let hB2 := HasTy.ctxConv (HasTy.sigmaCod h2) (.symm eA)
        let ⟨eB⟩ ← ops.conv E1 hUl1 hB1 hB2
        return ⟨.sigma eA eB⟩
      else .error "sigma conversion: level overflow"
    | _, _, _, _ => .error "sigma conversion outside universe"
  | .path A1 a1 b1, .path A2 a2 b2 =>
    match A, hA, ht, hu with
    | .univ l, _, h1, h2 =>
      if hl : l ≤ maxLevel then
        let Ed := E.dshift
        let hUl := TyOrTop.ofUniv Ed hl
        let ⟨eA⟩ ← ops.conv Ed hUl (.pathLine h1) (.pathLine h2)
        let hA10 : HasTy S Ψ Φ Γ (A1.dinst .zero) (.univ l) := .dinst (.pathLine h1) trivial
        let hA11 : HasTy S Ψ Φ Γ (A1.dinst .one) (.univ l) := .dinst (.pathLine h1) trivial
        let ha2 : HasTy S Ψ Φ Γ a2 (A1.dinst .zero) := .conv (.pathLeft h2) (.symm (.dinst eA trivial))
        let hb2 : HasTy S Ψ Φ Γ b2 (A1.dinst .one) := .conv (.pathRight h2) (.symm (.dinst eA trivial))
        let ⟨ea⟩ ← ops.conv E (.small hl hA10) (.pathLeft h1) ha2
        let ⟨eb⟩ ← ops.conv E (.small hl hA11) (.pathRight h1) hb2
        return ⟨.path eA ea eb⟩
      else .error "path conversion: level overflow"
    | _, _, _, _ => .error "path conversion outside universe"
  | .ipi A1, .ipi A2 =>
    match A, hA, ht, hu with
    | .univ l, _, h1, h2 =>
      if hl : l ≤ maxLevel then
        let Ed := E.dshift
        let ⟨eA⟩ ← ops.conv Ed (TyOrTop.ofUniv Ed hl) (.ipiBody h1) (.ipiBody h2)
        return ⟨.ipi E.wf eA⟩
      else .error "ipi conversion: level overflow"
    | _, _, _, _ => .error "ipi conversion outside universe"
  | .le x1 y1, .le x2 y2 =>
    match A, hA, ht, hu with
    | .univ l, _, _, _ =>
      if hl : l ≤ maxLevel then
        let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
        let ⟨hx1⟩ ← ops.check E x1 .nat natTy
        let ⟨hx2⟩ ← ops.check E x2 .nat natTy
        let ⟨hy1⟩ ← ops.check E y1 .nat natTy
        let ⟨hy2⟩ ← ops.check E y2 .nat natTy
        let ⟨ex⟩ ← ops.conv E natTy hx1 hx2
        let ⟨ey⟩ ← ops.conv E natTy hy1 hy2
        return ⟨liftUnivEq (Nat.zero_le l) hl (.le ex ey)⟩
      else .error "le conversion: level overflow"
    | _, _, _, _ => .error "le conversion outside universe"
  | .idTy D1 a1 b1, .idTy D2 a2 b2 =>
    match A, hA, ht, hu with
    | .univ l, _, h1, h2 =>
      if hl : l ≤ maxLevel then
        let hUl := TyOrTop.ofUniv E hl
        let hD1 := HasTy.idTyDom h1
        let ⟨eD⟩ ← ops.conv E hUl hD1 (.idTyDom h2)
        let ha2 := HasTy.conv (.idTyLeft h2) (.symm eD)
        let hb2 := HasTy.conv (.idTyRight h2) (.symm eD)
        let ⟨ea⟩ ← ops.conv E (.small hl hD1) (.idTyLeft h1) ha2
        let ⟨eb⟩ ← ops.conv E (.small hl hD1) (.idTyRight h1) hb2
        return ⟨.idTy eD ea eb⟩
      else .error "idTy conversion: level overflow"
    | _, _, _, _ => .error "idTy conversion outside universe"
  | .data d1 ps1, .data d2 ps2 =>
    if hdEq : d1 = d2 then
      match A, hA, hd : S[d1]? with
      | .univ l, _, some (.dataDecl decl) =>
        if hl : l ≤ maxLevel then
          if hdl : decl.level ≤ l then
            let ⟨eps⟩ ← convTms ops E ps1 ps2 decl.params
            have ed : EqTm S Ψ Φ Γ (.data d1 ps1) (.data d2 ps2) (.univ l) := by
              rw [← hdEq]; exact liftUnivEq hdl hl (.data hd eps)
            return ⟨ed⟩
          else .error "data universe level mismatch"
        else .error "data conversion: level overflow"
      | _, _, _ => .error "data conversion failed"
    else .error "distinct data types"
  | .app f1 a1, .app f2 a2 =>
    let inf1 ← ops.infer E f1
    let rPi ← whnfTy ops E inf1.hty
    match rPi.ty, rPi.hty, rPi.eq with
    | .pi D B, .small hl hPi, heqPi =>
      let hf1 : HasTy S Ψ Φ Γ f1 (.pi D B) := heqPi.convTy inf1.htm
      let ⟨hf2⟩ ← ops.check E f2 (.pi D B) (.small hl hPi)
      let ⟨ef⟩ ← ops.convNe E (.small hl hPi) hf1 hf2
      let hDTy : TyOrTop S Ψ Φ Γ D := .small hl (.piDom hPi)
      let ⟨ha1⟩ ← ops.check E a1 D hDTy
      let ⟨ha2⟩ ← ops.check E a2 D hDTy
      let ⟨ea⟩ ← ops.conv E hDTy ha1 ha2
      let hBa : HasTy S Ψ Φ Γ (B.inst a1) (.univ _) := .inst (.piCod hPi) ha1
      let ⟨cTy⟩ ← castEqTo ops E (.small hl hBa) hA
      return ⟨cTy.castEq (.app ef ea)⟩
    | _, _, _ => .error "app neutral conversion: head not a Pi"
  | .fst p1, .fst p2 =>
    let inf1 ← ops.infer E p1
    let rSg ← whnfTy ops E inf1.hty
    match rSg.ty, rSg.hty, rSg.eq with
    | .sigma D B, .small hl hSg, heqSg =>
      let hp1 : HasTy S Ψ Φ Γ p1 (.sigma D B) := heqSg.convTy inf1.htm
      let ⟨hp2⟩ ← ops.check E p2 (.sigma D B) (.small hl hSg)
      let ⟨ep⟩ ← ops.convNe E (.small hl hSg) hp1 hp2
      let ⟨cTy⟩ ← castEqTo ops E (.small hl (.sigmaDom hSg)) hA
      return ⟨cTy.castEq (.fst ep)⟩
    | _, _, _ => .error "fst neutral conversion: head not a Sigma"
  | .snd p1, .snd p2 =>
    let inf1 ← ops.infer E p1
    let rSg ← whnfTy ops E inf1.hty
    match rSg.ty, rSg.hty, rSg.eq with
    | .sigma D B, .small hl hSg, heqSg =>
      let hp1 : HasTy S Ψ Φ Γ p1 (.sigma D B) := heqSg.convTy inf1.htm
      let ⟨hp2⟩ ← ops.check E p2 (.sigma D B) (.small hl hSg)
      let ⟨ep⟩ ← ops.convNe E (.small hl hSg) hp1 hp2
      let hBfst : HasTy S Ψ Φ Γ (B.inst (.fst p1)) (.univ _) := .inst (.sigmaCod hSg) (.fst hp1)
      let ⟨cTy⟩ ← castEqTo ops E (.small hl hBfst) hA
      return ⟨cTy.castEq (.snd ep)⟩
    | _, _, _ => .error "snd neutral conversion: head not a Sigma"
  | .papp p1 r1, .papp p2 r2 =>
    let ⟨hr1⟩ ← checkIScoped Ψ r1
    let ⟨hr2⟩ ← checkIScoped Ψ r2
    match checkIEq hr1 hr2 with
    | none => .error "papp interval mismatch"
    | some ⟨er⟩ =>
      let inf1 ← ops.infer E p1
      let rP ← whnfTy ops E inf1.hty
      match rP.ty, rP.hty, rP.eq with
      | .path D a b, .small hl hPath, heqP =>
        let hp1 : HasTy S Ψ Φ Γ p1 (.path D a b) := heqP.convTy inf1.htm
        let ⟨hp2⟩ ← ops.check E p2 (.path D a b) (.small hl hPath)
        let ⟨ep⟩ ← ops.convNe E (.small hl hPath) hp1 hp2
        let hDr : HasTy S Ψ Φ Γ (D.dinst r1) (.univ _) := .dinst (.pathLine hPath) hr1
        let ⟨cTy⟩ ← castEqTo ops E (.small hl hDr) hA
        return ⟨cTy.castEq (.papp ep hr1 hr2 er)⟩
      | .ipi D, .small hl hIpi, heqI =>
        let hp1 : HasTy S Ψ Φ Γ p1 (.ipi D) := heqI.convTy inf1.htm
        let ⟨hp2⟩ ← ops.check E p2 (.ipi D) (.small hl hIpi)
        let ⟨ep⟩ ← ops.convNe E (.small hl hIpi) hp1 hp2
        let hDr : HasTy S Ψ Φ Γ (D.dinst r1) (.univ _) := .dinst (.ipiBody hIpi) hr1
        let ⟨cTy⟩ ← castEqTo ops E (.small hl hDr) hA
        return ⟨cTy.castEq (.iapp ep hr1 hr2 er)⟩
      | _, _, _ => .error "papp neutral conversion: head not Path/IPi"
  | .natAdd x1 y1, .natAdd x2 y2 =>
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let ⟨hx1⟩ ← ops.check E x1 .nat natTy
    let ⟨hx2⟩ ← ops.check E x2 .nat natTy
    let ⟨hy1⟩ ← ops.check E y1 .nat natTy
    let ⟨hy2⟩ ← ops.check E y2 .nat natTy
    let ⟨ex⟩ ← ops.conv E natTy hx1 hx2
    let ⟨ey⟩ ← ops.conv E natTy hy1 hy2
    let ⟨eTy⟩ ← ops.convTy E natTy hA
    return ⟨eTy.convEq (.natAdd ex ey)⟩
  | .natMul x1 y1, .natMul x2 y2 =>
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let ⟨hx1⟩ ← ops.check E x1 .nat natTy
    let ⟨hx2⟩ ← ops.check E x2 .nat natTy
    let ⟨hy1⟩ ← ops.check E y1 .nat natTy
    let ⟨hy2⟩ ← ops.check E y2 .nat natTy
    let ⟨ex⟩ ← ops.conv E natTy hx1 hx2
    let ⟨ey⟩ ← ops.conv E natTy hy1 hy2
    let ⟨eTy⟩ ← ops.convTy E natTy hA
    return ⟨eTy.convEq (.natMul ex ey)⟩
  | .natElim P1 z1 s1 n1, .natElim P2 z2 s2 n2 =>
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let infP ← ops.infer E P1
    let rP ← whnfTy ops E infP.hty
    match rP.ty, rP.hty, rP.eq with
    | .pi .nat (.univ l), hRP, heqP =>
      if hl : l ≤ maxLevel then
        let hP1 : HasTy S Ψ Φ Γ P1 (.pi .nat (.univ l)) := heqP.convTy infP.htm
        let ⟨hP2⟩ ← ops.check E P2 (.pi .nat (.univ l)) hRP
        let ⟨eP⟩ ← ops.conv E hRP hP1 hP2
        let hPz : HasTy S Ψ Φ Γ (.app P1 (.natLit 0)) (.univ l) := .app hP1 (.natLit 0 E.wf)
        let ⟨hz1⟩ ← ops.check E z1 (.app P1 (.natLit 0)) (.small hl hPz)
        let ⟨hz2⟩ ← ops.check E z2 (.app P1 (.natLit 0)) (.small hl hPz)
        let ⟨ez⟩ ← ops.conv E (.small hl hPz) hz1 hz2
        let hPshift : HasTy S Ψ Φ (.nat :: Γ) (.app P1.shift (.var 0)) (.univ l) :=
          .app (.wk hP1 (.nat E.wf)) (.var (.cons (.nat E.wf)) rfl)
        let hPss : HasTy S Ψ Φ (.app P1.shift (.var 0) :: .nat :: Γ)
            (.app P1.shift.shift (.natAdd (.var 1) (.natLit 1))) (.univ l) :=
          .app (.wk (.wk hP1 (.nat E.wf)) hPshift)
            (.natAdd (.var (.cons hPshift) rfl) (.natLit 1 (.cons hPshift)))
        let sTy := Tm.pi .nat (.pi (.app P1.shift (.var 0))
          (.app P1.shift.shift (.natAdd (.var 1) (.natLit 1))))
        let hsTy : TyOrTop S Ψ Φ Γ sTy :=
          .small hl (.pi (liftUniv (Nat.zero_le l) hl (.nat E.wf)) (.pi hPshift hPss))
        let ⟨hs1⟩ ← ops.check E s1 sTy hsTy
        let ⟨hs2⟩ ← ops.check E s2 sTy hsTy
        let ⟨es⟩ ← ops.conv E hsTy hs1 hs2
        let ⟨hn1⟩ ← ops.check E n1 .nat natTy
        let ⟨hn2⟩ ← ops.check E n2 .nat natTy
        let ⟨en⟩ ← ops.conv E natTy hn1 hn2
        let ⟨cTy⟩ ← castEqTo ops E (.small hl (.app hP1 hn1)) hA
        return ⟨cTy.castEq (.natElim eP ez es en)⟩
      else .error "natElim conversion: level overflow"
    | _, _, _ => .error "natElim conversion: motive not nat -> U_l"
  | .boolElim P1 t1 f1 b1, .boolElim P2 t2 f2 b2 =>
    let boolTy : TyOrTop S Ψ Φ Γ .bool := .small (by decide) (.bool E.wf)
    let infP ← ops.infer E P1
    let rP ← whnfTy ops E infP.hty
    match rP.ty, rP.hty, rP.eq with
    | .pi .bool (.univ l), hRP, heqP =>
      if hl : l ≤ maxLevel then
        let hP1 : HasTy S Ψ Φ Γ P1 (.pi .bool (.univ l)) := heqP.convTy infP.htm
        let ⟨hP2⟩ ← ops.check E P2 (.pi .bool (.univ l)) hRP
        let ⟨eP⟩ ← ops.conv E hRP hP1 hP2
        let hPt : HasTy S Ψ Φ Γ (.app P1 .btrue) (.univ l) := .app hP1 (.btrue E.wf)
        let hPf : HasTy S Ψ Φ Γ (.app P1 .bfalse) (.univ l) := .app hP1 (.bfalse E.wf)
        let ⟨ht1⟩ ← ops.check E t1 (.app P1 .btrue) (.small hl hPt)
        let ⟨ht2⟩ ← ops.check E t2 (.app P1 .btrue) (.small hl hPt)
        let ⟨et⟩ ← ops.conv E (.small hl hPt) ht1 ht2
        let ⟨hf1⟩ ← ops.check E f1 (.app P1 .bfalse) (.small hl hPf)
        let ⟨hf2⟩ ← ops.check E f2 (.app P1 .bfalse) (.small hl hPf)
        let ⟨ef⟩ ← ops.conv E (.small hl hPf) hf1 hf2
        let ⟨hb1⟩ ← ops.check E b1 .bool boolTy
        let ⟨hb2⟩ ← ops.check E b2 .bool boolTy
        let ⟨eb⟩ ← ops.conv E boolTy hb1 hb2
        let ⟨cTy⟩ ← castEqTo ops E (.small hl (.app hP1 hb1)) hA
        return ⟨cTy.castEq (.boolElim eP et ef eb)⟩
      else .error "boolElim conversion: level overflow"
    | _, _, _ => .error "boolElim conversion: motive not bool -> U_l"
  | .idRefl D1 a1, .idRefl D2 a2 =>
    let iD1 ← ops.inferTy E D1
    let iD2 ← ops.inferTy E D2
    let l := max iD1.lvl iD2.lvl
    have hl : l ≤ maxLevel := Nat.max_le.2 ⟨iD1.hle, iD2.hle⟩
    let hD1 := liftUniv (Nat.le_max_left _ _) hl iD1.htm
    let hD2 := liftUniv (Nat.le_max_right _ _) hl iD2.htm
    let ⟨eD⟩ ← ops.conv E (TyOrTop.ofUniv E hl) hD1 hD2
    let ⟨ha1⟩ ← ops.check E a1 D1 (.small hl hD1)
    let ⟨ha2⟩ ← ops.check E a2 D1 (.small hl hD1)
    let ⟨ea⟩ ← ops.conv E (.small hl hD1) ha1 ha2
    let ⟨eTy⟩ ← ops.convTy E (.small hl (.idTy hD1 ha1 ha1)) hA
    return ⟨eTy.convEq (.idRefl eD ea)⟩
  | .ctor d1 c1 ps1 args1, .ctor d2 c2 ps2 args2 =>
    if hdc : d1 = d2 ∧ c1 = c2 then
      match hd : S[d1]? with
      | some (.dataDecl decl) =>
        if hdl : decl.level ≤ maxLevel then
          match hc : decl.ctors[c1]? with
          | some cdecl =>
            match splitTmList cdecl.nonRec.length args1, splitTmList cdecl.nonRec.length args2 with
            | some ⟨(nr1, rs1), h1⟩, some ⟨(nr2, rs2), h2⟩ =>
              let ⟨eps⟩ ← convTms ops E ps1 ps2 decl.params
              let ⟨hps1⟩ ← checkTms ops E ps1 decl.params
              let hD : TyOrTop S Ψ Φ Γ (.data d1 ps1) := .small hdl (.data hd hps1)
              let ⟨enr⟩ ← convTms ops E nr1 nr2 (instParams ps1 cdecl.nonRec)
              let ⟨ers⟩ ← convRecArgs ops E (.data d1 ps1) hD rs1 rs2 cdecl.numRec
              let ⟨eTy⟩ ← ops.convTy E hD hA
              have ect : EqTm S Ψ Φ Γ (.ctor d1 c1 ps1 args1) (.ctor d2 c2 ps2 args2) (.data d1 ps1) := by
                rw [← hdc.1, ← hdc.2, ← h1, ← h2]
                exact EqTm.ctor hd hc eps enr ers
              return ⟨eTy.convEq ect⟩
            | _, _ => .error "ctor conversion: argument count mismatch"
          | none => .error "ctor conversion: invalid constructor"
        else .error "ctor conversion: level overflow"
      | _ => .error "ctor conversion: invalid data type"
    else .error "distinct constructors"
  | .dataElim d1 ps1 P1 ms1 t1, .dataElim d2 ps2 P2 ms2 t2 =>
    if hdEq : d1 = d2 then
      match hd : S[d1]? with
      | some (.dataDecl decl) =>
        if hdl : decl.level ≤ maxLevel then
          let ⟨eps⟩ ← convTms ops E ps1 ps2 decl.params
          let ⟨hps1⟩ ← checkTms ops E ps1 decl.params
          let hD : TyOrTop S Ψ Φ Γ (.data d1 ps1) := .small hdl (.data hd hps1)
          let infP ← ops.infer E P1
          let rP ← whnfTy ops E infP.hty
          match rP.ty with
          | .pi _ (.univ l) =>
            if hl : l ≤ maxLevel then
              let pTyExpected := Tm.pi (.data d1 ps1) (.univ l)
              let iPTy ← ops.inferTy E pTyExpected
              let ⟨ePTy⟩ ← ops.convTy E (.small iPTy.hle iPTy.htm) rP.hty
              let hP1 : HasTy S Ψ Φ Γ P1 pTyExpected :=
                ePTy.symm.convTy (rP.eq.convTy infP.htm)
              let ⟨hP2⟩ ← ops.check E P2 pTyExpected (.small iPTy.hle iPTy.htm)
              let ⟨eP⟩ ← ops.conv E (.small iPTy.hle iPTy.htm) hP1 hP2
              let ⟨ems⟩ ← convMethods ops E d1 ps1 P1 decl.ctors 0 ms1 ms2
              let ⟨ht1⟩ ← ops.check E t1 (.data d1 ps1) hD
              let ⟨ht2⟩ ← ops.check E t2 (.data d1 ps1) hD
              let ⟨et⟩ ← ops.conv E hD ht1 ht2
              let ⟨cTy⟩ ← castEqTo ops E (.small hl (.app hP1 ht1)) hA
              have ede : EqTm S Ψ Φ Γ (.dataElim d1 ps1 P1 ms1 t1) (.dataElim d2 ps2 P2 ms2 t2) (.app P1 t1) := by
                rw [← hdEq]; exact EqTm.dataElim hd eps eP ems et
              return ⟨cTy.castEq ede⟩
            else .error "dataElim conversion: level overflow"
          | _ => .error "dataElim conversion: motive not a Pi into universe"
        else .error "dataElim conversion: level overflow"
      | _ => .error "dataElim conversion: invalid data type"
    else .error "distinct dataElims"
  | .transp B1 φ1 a1, .transp B2 φ2 a2 =>
    let ⟨hφ12⟩ ← checkEntails φ1 φ2
    let ⟨hφ21⟩ ← checkEntails φ2 φ1
    let Ed := E.dshift
    let iB1 ← ops.inferTy Ed B1
    let iB2 ← ops.inferTy Ed B2
    let l := max iB1.lvl iB2.lvl
    have hl : l ≤ maxLevel := Nat.max_le.2 ⟨iB1.hle, iB2.hle⟩
    let hB1 := liftUniv (Nat.le_max_left _ _) hl iB1.htm
    let hB2 := liftUniv (Nat.le_max_right _ _) hl iB2.htm
    let ⟨eB⟩ ← ops.conv Ed (TyOrTop.ofUniv Ed hl) hB1 hB2
    let hB0 : TyOrTop S Ψ Φ Γ (B1.dinst .zero) := .small hl (.dinst hB1 trivial)
    let hB1Ty : TyOrTop S Ψ Φ Γ (B1.dinst .one) := .small hl (.dinst hB1 trivial)
    let ⟨ha1⟩ ← ops.check E a1 (B1.dinst .zero) hB0
    let ⟨ha2⟩ ← ops.check E a2 (B1.dinst .zero) hB0
    let ⟨ea⟩ ← ops.conv E hB0 ha1 ha2
    let ⟨eTy⟩ ← ops.convTy E hB1Ty hA
    let htr1 := eTy.symm.convTy ht
    let htr2 := eTy.symm.convTy hu
    return ⟨eTy.convEq (.transp htr1 htr2 eB hφ12 hφ21 ea)⟩
  | .hcomp B1 φ1 u1 a1, .hcomp B2 φ2 u2 a2 =>
    let ⟨hφ1⟩ ← checkIScoped Ψ φ1
    let ⟨hφ12⟩ ← checkEntails φ1 φ2
    let ⟨hφ21⟩ ← checkEntails φ2 φ1
    let iB1 ← ops.inferTy E B1
    let iB2 ← ops.inferTy E B2
    let l := max iB1.lvl iB2.lvl
    have hl : l ≤ maxLevel := Nat.max_le.2 ⟨iB1.hle, iB2.hle⟩
    let hB1 := liftUniv (Nat.le_max_left _ _) hl iB1.htm
    let hB2 := liftUniv (Nat.le_max_right _ _) hl iB2.htm
    let ⟨eB⟩ ← ops.conv E (TyOrTop.ofUniv E hl) hB1 hB2
    let Ec := (E.restrict (cof_scoped E.hΦ hφ1) (ent_cof_left Φ φ1)).dshift
    let hB1c : TyOrTop S (Ψ + 1) (cof Φ φ1).shift Γ.dshift B1.dshift :=
      .small hl (.dwk (.restrict (cof_scoped E.hΦ hφ1) (ent_cof_left Φ φ1) hB1))
    let ⟨hu1⟩ ← ops.check Ec u1 B1.dshift hB1c
    let ⟨hu2⟩ ← ops.check Ec u2 B1.dshift hB1c
    let ⟨eu⟩ ← ops.conv Ec hB1c hu1 hu2
    let ⟨ha1⟩ ← ops.check E a1 B1 (.small hl hB1)
    let ⟨ha2⟩ ← ops.check E a2 B1 (.small hl hB1)
    let ⟨ea⟩ ← ops.conv E (.small hl hB1) ha1 ha2
    let ⟨eTy⟩ ← ops.convTy E (.small hl hB1) hA
    return ⟨eTy.convEq (.hcomp (eTy.symm.convTy ht) (eTy.symm.convTy hu) eB hφ12 hφ21 eu ea)⟩
  | _, _ => .error "terms are not convertible"

/-- Apply face endpoint substitutions from a face `c` entailed by `Φ` to a term `t`. -/
def applyFace {S Ψ Φ Γ A} (E : KCtx S Ψ Φ Γ) (hA : TyOrTop S Ψ Φ Γ A) :
    I.Face → (t : Tm) → HasTy S Ψ Φ Γ t A → Red S Ψ Φ Γ t A
  | [], t, ht => ⟨t, .refl ht⟩
  | (i, d) :: rest, t, ht =>
    if hi : i < Ψ then
      if hent : I.Entails Φ (I.lit i d) then
        let t' := t.dset i (I.ofDir d)
        if _ : t' = t then applyFace E hA rest t ht
        else
          match A, hA, ht with
          | _, .small hl hAs, ht =>
            let e1 : EqTm S Ψ Φ Γ t t' _ := .face hi hent hAs ht
            let r2 := applyFace E (.small hl hAs) rest t' (.eqR e1)
            ⟨r2.tm, .trans e1 r2.eq⟩
          | _, .top hwf, ht =>
            let e1 : EqTm S Ψ Φ Γ t t' (.univ maxLevel) := .faceU hi hent ht
            let r2 := applyFace E (.top hwf) rest t' (.eqR e1)
            ⟨r2.tm, .trans e1 r2.eq⟩
      else applyFace E hA rest t ht
    else applyFace E hA rest t ht

/-- Split conversion across a list of faces covering `Φ`. -/
def splitConvFaces {S Ψ Φ Γ t u A} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (hA : TyOrTop S Ψ Φ Γ A) (ht : HasTy S Ψ Φ Γ t A) (hu : HasTy S Ψ Φ Γ u A) :
    (cs : List I.Face) →
    (∀ c ∈ cs, ∀ l ∈ c, l.1 < Ψ) →
    I.Entails Φ (I.ofFaces cs) →
    Except String (PLift (EqTm S Ψ Φ Γ t u A))
  | [], _, h0 => return ⟨.absurd h0 ht hu⟩
  | c :: cs, hsc, hent => do
    let hcSc : (I.ofFace c).Scoped Ψ := scoped_ofFace (hsc c (List.mem_cons_self ..))
    let hcsSc : (I.ofFaces cs).Scoped Ψ := scoped_ofFaces (fun c' hc' => hsc c' (List.mem_cons_of_mem _ hc'))
    let Ec := E.restrict (cof_scoped E.hΦ hcSc) (ent_cof_left Φ (I.ofFace c))
    let hAc := hA.restrict (cof_scoped E.hΦ hcSc) (ent_cof_left Φ (I.ofFace c))
    let htc := HasTy.restrict (cof_scoped E.hΦ hcSc) (ent_cof_left Φ (I.ofFace c)) ht
    let huc := HasTy.restrict (cof_scoped E.hΦ hcSc) (ent_cof_left Φ (I.ofFace c)) hu
    let ⟨e1⟩ ← ops.conv Ec hAc htc huc
    let Ecs := E.restrict (cof_scoped E.hΦ hcsSc) (ent_cof_left Φ (I.ofFaces cs))
    let hAcs := hA.restrict (cof_scoped E.hΦ hcsSc) (ent_cof_left Φ (I.ofFaces cs))
    let htcs := HasTy.restrict (cof_scoped E.hΦ hcsSc) (ent_cof_left Φ (I.ofFaces cs)) ht
    let hucs := HasTy.restrict (cof_scoped E.hΦ hcsSc) (ent_cof_left Φ (I.ofFaces cs)) hu
    let ⟨e2⟩ ← splitConvFaces ops Ecs hAcs htcs hucs cs
      (fun c' hc' => hsc c' (List.mem_cons_of_mem _ hc')) (ent_cof_right Φ (I.ofFaces cs))
    return ⟨.local hcSc hcsSc hent ht hu e1 e2⟩

/-- Type-directed conversion once the type `A` is in WHNF. -/
private def convWhnf {S Ψ Φ Γ t u A} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (hA : TyOrTop S Ψ Φ Γ A) (ht : HasTy S Ψ Φ Γ t A) (hu : HasTy S Ψ Φ Γ u A) :
    Except String (PLift (EqTm S Ψ Φ Γ t u A)) :=
  match A, hA, ht, hu with
  | .le _ _, _, ht', hu' => pure ⟨.leIrr ht' hu'⟩
  | .pi D B, .small hl hPi, ht', hu' => do
    let E1 := E.ext hl (.piDom hPi)
    let hv : HasTy S Ψ Φ (D :: Γ) (.var 0) D.shift := .var E1.wf rfl
    let hBt : HasTy S Ψ Φ (D :: Γ) (.app t.shift (.var 0)) B := by
      have h1 := HasTy.app (.wk ht' (.piDom hPi)) hv
      simpa [Tm.shift, tm_shift_inst_var0] using h1
    let hBu : HasTy S Ψ Φ (D :: Γ) (.app u.shift (.var 0)) B := by
      have h1 := HasTy.app (.wk hu' (.piDom hPi)) hv
      simpa [Tm.shift, tm_shift_inst_var0] using h1
    let ⟨eBody⟩ ← ops.conv E1 (.small hl (.piCod hPi)) hBt hBu
    return ⟨.trans (.piEta ht') (.trans (.lam hPi eBody) (.symm (.piEta hu')))⟩
  | .sigma D B, .small (l := l) hl hSg, ht', hu' => do
    let ⟨e1⟩ ← ops.conv E (.small hl (.sigmaDom hSg)) (.fst ht') (.fst hu')
    let hBfst : HasTy S Ψ Φ Γ (B.inst (.fst t)) (.univ l) := .inst (.sigmaCod hSg) (.fst ht')
    let hsndRes : Except String (PLift (HasTy S Ψ Φ Γ (.snd u) (B.inst (.fst t)))) :=
      if hlt : l + 1 ≤ maxLevel then
        let hPiU : HasTy S Ψ Φ Γ (.pi D (.univ l)) (.univ (l + 1)) :=
          .pi (.cumul hlt (.sigmaDom hSg)) (.univ hlt (.cons (.sigmaDom hSg)))
        let hLam : HasTy S Ψ Φ Γ (.lam D B) (.pi D (.univ l)) := .lam hPiU (.sigmaCod hSg)
        let eApp : EqTm S Ψ Φ Γ (.app (.lam D B) (.fst t)) (.app (.lam D B) (.fst u)) (.univ l) :=
          .app (.refl hLam) e1
        let eB : EqTm S Ψ Φ Γ (B.inst (.fst t)) (B.inst (.fst u)) (.univ l) :=
          .trans (.symm (.piBeta (.eqL eApp))) (.trans eApp (.piBeta (.eqR eApp)))
        .ok ⟨HasTy.conv (.snd hu') (.symm eB)⟩
      else if hfeq : Tm.fst t = Tm.fst u then
        .ok ⟨hfeq ▸ HasTy.snd hu'⟩
      else
        .error "sigma eta at top universe U_4 requires syntactically equal first projections"
    let ⟨hsndU⟩ ← hsndRes
    let ⟨e2⟩ ← ops.conv E (.small hl hBfst) (.snd ht') hsndU
    return ⟨.trans (.sigmaEta ht') (.trans (.pair hSg e1 e2) (.symm (.sigmaEta hu')))⟩
  | .path D a b, .small hl hPath, ht', hu' => do
    let Ed := E.dshift
    have hds : ∀ x : Tm, HasTy S Ψ Φ Γ x (.path D a b) →
        HasTy S (Ψ + 1) Φ.shift Γ.dshift (.papp x.dshift (.var 0)) D := fun x hx => by
      have h1 : HasTy S (Ψ + 1) Φ.shift Γ.dshift (.papp x.dshift (.var 0))
          ((D.ren id (Tm.upRen Nat.succ)).dinst (.var 0)) :=
        .papp (.dwk hx) (Nat.zero_lt_succ Ψ)
      simpa [Tm.dshift, tm_dshift_dinst_var0] using h1
    let ⟨eBody⟩ ← ops.conv Ed (.small hl (.pathLine hPath)) (hds t ht') (hds u hu')
    return ⟨.trans (.pathEta ht') (.trans (.plam hPath (.eqR (.pathEta ht')) (.eqR (.pathEta hu')) eBody)
      (.symm (.pathEta hu')))⟩
  | .ipi D, .small hl hIpi, ht', hu' => do
    let Ed := E.dshift
    have hds : ∀ x : Tm, HasTy S Ψ Φ Γ x (.ipi D) →
        HasTy S (Ψ + 1) Φ.shift Γ.dshift (.papp x.dshift (.var 0)) D := fun x hx => by
      have h1 : HasTy S (Ψ + 1) Φ.shift Γ.dshift (.papp x.dshift (.var 0))
          ((D.ren id (Tm.upRen Nat.succ)).dinst (.var 0)) :=
        .iapp (.dwk hx) (Nat.zero_lt_succ Ψ)
      simpa [Tm.dshift, tm_dshift_dinst_var0] using h1
    let ⟨eBody⟩ ← ops.conv Ed (.small hl (.ipiBody hIpi)) (hds t ht') (hds u hu')
    return ⟨.trans (.ipiEta ht') (.trans (.ilam hIpi eBody) (.symm (.ipiEta hu')))⟩
  | .nat, hNat, ht', hu' => do
    let rt ← nfNat ops E 8 ht'
    let ru ← nfNat ops E 8 hu'
    if hEq : rt.tm = ru.tm then
      return ⟨.trans rt.eq (hEq ▸ EqTm.symm ru.eq)⟩
    let atoms := Tm.numAtoms (Tm.toNum rt.tm) ++ Tm.numAtoms (Tm.toNum ru.tm)
    let nc0 := buildNatConvRefl ops E atoms
    if hsame0 : sameNumber nc0.conv (Tm.toNum rt.tm) (Tm.toNum ru.tm) = true then
      let emid : EqTm S Ψ Φ Γ rt.tm ru.tm .nat :=
        .natConv nc0.conv nc0.sound (.eqR rt.eq) (.eqR ru.eq) hsame0
      return ⟨.trans rt.eq (.trans emid (.symm ru.eq))⟩
    let nc := buildNatConv ops E atoms
    if hsame : sameNumber nc.conv (Tm.toNum rt.tm) (Tm.toNum ru.tm) = true then
      let emid : EqTm S Ψ Φ Γ rt.tm ru.tm .nat :=
        .natConv nc.conv nc.sound (.eqR rt.eq) (.eqR ru.eq) hsame
      return ⟨.trans rt.eq (.trans emid (.symm ru.eq))⟩
    else
      let ⟨emid⟩ ← convStruct ops E hNat (.eqR rt.eq) (.eqR ru.eq)
      return ⟨.trans rt.eq (.trans emid (.symm ru.eq))⟩
  | _, hA', ht', hu' => do
    let rt ← ops.whnf E ht'
    let ru ← ops.whnf E hu'
    if hEq : rt.tm = ru.tm then
      return ⟨.trans rt.eq (hEq ▸ EqTm.symm ru.eq)⟩
    let ⟨emid⟩ ← convStruct ops E hA' (.eqR rt.eq) (.eqR ru.eq)
    return ⟨.trans rt.eq (.trans emid (.symm ru.eq))⟩

/-- Main type-directed conversion step. -/
def convStep {S Ψ Φ Γ t u A} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (hA : TyOrTop S Ψ Φ Γ A) (ht : HasTy S Ψ Φ Γ t A) (hu : HasTy S Ψ Φ Γ u A) :
    Except String (PLift (EqTm S Ψ Φ Γ t u A)) := do
  if h0 : I.Entails Φ .zero then return ⟨.absurd h0 ht hu⟩
  if hEq : t = u then return ⟨hEq ▸ .refl ht⟩
  -- Split multi-face cofibrations
  if _ : Φ.faces.length > 1 then
    return ← splitConvFaces ops E hA ht hu Φ.faces (faces_scoped E.hΦ) (ent_ofFaces Φ)
  -- Apply endpoint substitutions on a single face if any change the terms
  match Φ.faces with
  | [c] =>
    let rt := applyFace E hA c t ht
    let ru := applyFace E hA c u hu
    if _ : rt.tm ≠ t ∨ ru.tm ≠ u then
      let ⟨e⟩ ← ops.conv E hA (.eqR rt.eq) (.eqR ru.eq)
      return ⟨.trans rt.eq (.trans e (.symm ru.eq))⟩
  | _ => pure ()
  -- Reduce the type to WHNF and do type-directed conversion
  let rA ← whnfTy ops E hA
  let ⟨e'⟩ ← convWhnf ops E rA.hty (rA.eq.convTy ht) (rA.eq.convTy hu)
  return ⟨rA.eq.symm.convEq e'⟩

/-- Structural neutral-spine conversion without η-expansion (prevents η loops on curried apps). -/
def convNeStep {S Ψ Φ Γ t u A} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (hA : TyOrTop S Ψ Φ Γ A) (ht : HasTy S Ψ Φ Γ t A) (hu : HasTy S Ψ Φ Γ u A) :
    Except String (PLift (EqTm S Ψ Φ Γ t u A)) := do
  if h0 : I.Entails Φ .zero then return ⟨.absurd h0 ht hu⟩
  if hEq : t = u then return ⟨hEq ▸ .refl ht⟩
  let rt ← ops.whnf E ht
  let ru ← ops.whnf E hu
  if hEq' : rt.tm = ru.tm then
    return ⟨.trans rt.eq (hEq' ▸ EqTm.symm ru.eq)⟩
  let ⟨emid⟩ ← convStruct ops E hA (.eqR rt.eq) (.eqR ru.eq)
  return ⟨.trans rt.eq (.trans emid (.symm ru.eq))⟩

def convTyStep {S Ψ Φ Γ A B} (ops : Ops S) (E : KCtx S Ψ Φ Γ)
    (hA : TyOrTop S Ψ Φ Γ A) (hB : TyOrTop S Ψ Φ Γ B) :
    Except String (PLift (TyEq S Ψ Φ Γ A B)) := do
  if hEq : A = B then return ⟨hEq ▸ .refl hA⟩
  match A, B, hA, hB with
  | _, _, .small hlA h1, .small hlB h2 =>
    let l := max _ _
    have hl : l ≤ maxLevel := Nat.max_le.2 ⟨hlA, hlB⟩
    let h1' := liftUniv (Nat.le_max_left _ _) hl h1
    let h2' := liftUniv (Nat.le_max_right _ _) hl h2
    let ⟨e⟩ ← ops.conv E (TyOrTop.ofUniv E hl) h1' h2'
    return ⟨.small hl e⟩
  | _, _, .top hwf, .top _ => return ⟨.refl (.top hwf)⟩
  | _, _, _, _ => .error "type conversion mismatch between small type and top universe"

/-! ## Type inference (`inferStep`) and bidirectional checking (`checkStep`) -/

def inferStep {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) (t : Tm) :
    Except String (Inf S Ψ Φ Γ t) :=
  match t with
  | .var x =>
    match hx : Γ.lookup x with
    | some A =>
      match hlv : E.lvls[x]? with
      | some l =>
        have hspec : l ≤ maxLevel ∧ HasTy S Ψ Φ Γ A (.univ l) := by
          obtain ⟨l', hl', hle, hty⟩ := E.hlvls x A hx
          rw [hlv] at hl'; cases hl'; exact ⟨hle, hty⟩
        return ⟨A, .small hspec.1 hspec.2, .var E.wf hx⟩
      | none => .error "context variable level missing"
    | none => .error s!"unbound variable {x}"
  | .const k =>
    match hk : S[k]? with
    | some (.defDecl ty lvl _ _) =>
      if hlvl : lvl ≤ maxLevel then
        return ⟨ty, .small hlvl (.constTy hk E.wf), .const hk E.wf⟩
      else .error "constant level exceeds maxLevel"
    | _ => .error s!"unknown constant {k}"
  | .univ l =>
    if hl : l + 1 ≤ maxLevel then
      return ⟨.univ (l + 1), TyOrTop.ofUniv E hl, .univ hl E.wf⟩
    else .error s!"universe U_{l} has no type (maxLevel = {maxLevel})"
  | .pi A B => do
    let iA ← ops.inferTy E A
    let iB ← ops.inferTy (E.ext iA.hle iA.htm) B
    let l := max iA.lvl iB.lvl
    have hl : l ≤ maxLevel := Nat.max_le.2 ⟨iA.hle, iB.hle⟩
    let hA' := liftUniv (Nat.le_max_left _ _) hl iA.htm
    let hB' := liftUniv (Nat.le_max_right _ _) hl iB.htm
    return ⟨.univ l, TyOrTop.ofUniv E hl, .pi hA' hB'⟩
  | .lam A body => do
    let iA ← ops.inferTy E A
    let infB ← ops.infer (E.ext iA.hle iA.htm) body
    match infB.ty, infB.hty, infB.htm with
    | tyB, .small hlB hB, htmB =>
      let l := max iA.lvl _
      have hl : l ≤ maxLevel := Nat.max_le.2 ⟨iA.hle, hlB⟩
      let hPi : HasTy S Ψ Φ Γ (.pi A tyB) (.univ l) :=
        .pi (liftUniv (Nat.le_max_left _ _) hl iA.htm) (liftUniv (Nat.le_max_right _ _) hl hB)
      return ⟨.pi A tyB, .small hl hPi, .lam hPi htmB⟩
    | _, .top _, _ => .error "lambda codomain cannot be top universe U_4"
  | .app f a => do
    let infF ← ops.infer E f
    let rPi ← whnfTy ops E infF.hty
    match rPi.ty, rPi.hty, rPi.eq with
    | .pi A B, .small hl hPi, heqPi =>
      let hfPi : HasTy S Ψ Φ Γ f (.pi A B) := heqPi.convTy infF.htm
      let ⟨ha⟩ ← ops.check E a A (.small hl (.piDom hPi))
      let hBa : HasTy S Ψ Φ Γ (B.inst a) (.univ _) := .inst (.piCod hPi) ha
      return ⟨B.inst a, .small hl hBa, .app hfPi ha⟩
    | _, _, _ => .error "application of non-function"
  | .sigma A B => do
    let iA ← ops.inferTy E A
    let iB ← ops.inferTy (E.ext iA.hle iA.htm) B
    let l := max iA.lvl iB.lvl
    have hl : l ≤ maxLevel := Nat.max_le.2 ⟨iA.hle, iB.hle⟩
    return ⟨.univ l, TyOrTop.ofUniv E hl,
      .sigma (liftUniv (Nat.le_max_left _ _) hl iA.htm) (liftUniv (Nat.le_max_right _ _) hl iB.htm)⟩
  | .fst p => do
    let infP ← ops.infer E p
    let rSg ← whnfTy ops E infP.hty
    match rSg.ty, rSg.hty, rSg.eq with
    | .sigma A B, .small hl hSg, heqSg =>
      let hpSg : HasTy S Ψ Φ Γ p (.sigma A B) := heqSg.convTy infP.htm
      return ⟨A, .small hl (.sigmaDom hSg), .fst hpSg⟩
    | _, _, _ => .error "fst of non-pair"
  | .snd p => do
    let infP ← ops.infer E p
    let rSg ← whnfTy ops E infP.hty
    match rSg.ty, rSg.hty, rSg.eq with
    | .sigma A B, .small hl hSg, heqSg =>
      let hpSg : HasTy S Ψ Φ Γ p (.sigma A B) := heqSg.convTy infP.htm
      let hBfst : HasTy S Ψ Φ Γ (B.inst (.fst p)) (.univ _) := .inst (.sigmaCod hSg) (.fst hpSg)
      return ⟨B.inst (.fst p), .small hl hBfst, .snd hpSg⟩
    | _, _, _ => .error "snd of non-pair"
  | .path A a b => do
    let iA ← ops.inferTy E.dshift A
    let hA0 : HasTy S Ψ Φ Γ (A.dinst .zero) (.univ iA.lvl) := .dinst iA.htm trivial
    let hA1 : HasTy S Ψ Φ Γ (A.dinst .one) (.univ iA.lvl) := .dinst iA.htm trivial
    let ⟨ha⟩ ← ops.check E a (A.dinst .zero) (.small iA.hle hA0)
    let ⟨hb⟩ ← ops.check E b (A.dinst .one) (.small iA.hle hA1)
    return ⟨.univ iA.lvl, TyOrTop.ofUniv E iA.hle, .path iA.htm ha hb⟩
  | .papp p r => do
    let ⟨hr⟩ ← checkIScoped Ψ r
    let infP ← ops.infer E p
    let rP ← whnfTy ops E infP.hty
    match rP.ty, rP.hty, rP.eq with
    | .path A a b, .small hl hPath, heqP =>
      let hpP : HasTy S Ψ Φ Γ p (.path A a b) := heqP.convTy infP.htm
      return ⟨A.dinst r, .small hl (.dinst (.pathLine hPath) hr), .papp hpP hr⟩
    | .ipi A, .small hl hIpi, heqI =>
      let hpI : HasTy S Ψ Φ Γ p (.ipi A) := heqI.convTy infP.htm
      return ⟨A.dinst r, .small hl (.dinst (.ipiBody hIpi) hr), .iapp hpI hr⟩
    | _, _, _ => .error "path application of non-path"
  | .ipi A => do
    let iA ← ops.inferTy E.dshift A
    return ⟨.univ iA.lvl, TyOrTop.ofUniv E iA.hle, .ipi E.wf iA.htm⟩
  | .transp A φ a => do
    let ⟨hφ⟩ ← checkIScoped Ψ φ
    let iA ← ops.inferTy E.dshift A
    let hA0 : HasTy S Ψ Φ Γ (A.dinst .zero) (.univ iA.lvl) := .dinst iA.htm trivial
    let hA1 : HasTy S Ψ Φ Γ (A.dinst .one) (.univ iA.lvl) := .dinst iA.htm trivial
    let Ec := (E.restrict (cof_scoped E.hΦ hφ) (ent_cof_left Φ φ)).dshift
    let hAc : HasTy S (Ψ + 1) (cof Φ φ).shift Γ.dshift A (.univ iA.lvl) :=
      .restrict (scoped_shift (cof_scoped E.hΦ hφ))
        (entails_shift (ent_cof_left Φ φ)) iA.htm
    let hA0c : HasTy S (Ψ + 1) (cof Φ φ).shift Γ.dshift (A.dinst .zero).dshift (.univ iA.lvl) :=
      .dwk (.restrict (cof_scoped E.hΦ hφ) (ent_cof_left Φ φ) hA0)
    let ⟨eConst⟩ ← ops.conv Ec (TyOrTop.ofUniv Ec iA.hle) hAc hA0c
    let ⟨ha⟩ ← ops.check E a (A.dinst .zero) (.small iA.hle hA0)
    return ⟨A.dinst .one, .small iA.hle hA1, .transp iA.htm hφ eConst ha⟩
  | .hcomp A φ u a => do
    let ⟨hφ⟩ ← checkIScoped Ψ φ
    let iA ← ops.inferTy E A
    let Ec0 := E.restrict (cof_scoped E.hΦ hφ) (ent_cof_left Φ φ)
    let Ec := Ec0.dshift
    let hAc0 : HasTy S Ψ (cof Φ φ) Γ A (.univ iA.lvl) :=
      .restrict (cof_scoped E.hΦ hφ) (ent_cof_left Φ φ) iA.htm
    let ⟨hu⟩ ← ops.check Ec u A.dshift (.small iA.hle (.dwk hAc0))
    let ⟨ha⟩ ← ops.check E a A (.small iA.hle iA.htm)
    let hu0 : HasTy S Ψ (cof Φ φ) Γ (u.dinst .zero) A := by
      have h1 := HasTy.dinst hu (r := .zero) trivial
      rwa [tm_dshift_dinst] at h1
    let hac : HasTy S Ψ (cof Φ φ) Γ a A :=
      .restrict (cof_scoped E.hΦ hφ) (ent_cof_left Φ φ) ha
    let ⟨ehub⟩ ← ops.conv Ec0 (.small iA.hle hAc0) hu0 hac
    return ⟨A, .small iA.hle iA.htm, .hcomp iA.htm hφ hu ha ehub⟩
  | .nat => return ⟨.univ 0, TyOrTop.ofUniv E (by decide), .nat E.wf⟩
  | .natLit n => return ⟨.nat, .small (by decide) (.nat E.wf), .natLit n E.wf⟩
  | .natAdd x y => do
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let ⟨hx⟩ ← ops.check E x .nat natTy
    let ⟨hy⟩ ← ops.check E y .nat natTy
    return ⟨.nat, natTy, .natAdd hx hy⟩
  | .natMul x y => do
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let ⟨hx⟩ ← ops.check E x .nat natTy
    let ⟨hy⟩ ← ops.check E y .nat natTy
    return ⟨.nat, natTy, .natMul hx hy⟩
  | .natElim P z s n => do
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let infP ← ops.infer E P
    let rP ← whnfTy ops E infP.hty
    match rP.ty, rP.eq with
    | .pi .nat (.univ l), heqP =>
      if hl : l ≤ maxLevel then
        let hP : HasTy S Ψ Φ Γ P (.pi .nat (.univ l)) := heqP.convTy infP.htm
        let hPz : HasTy S Ψ Φ Γ (.app P (.natLit 0)) (.univ l) := .app hP (.natLit 0 E.wf)
        let ⟨hz⟩ ← ops.check E z (.app P (.natLit 0)) (.small hl hPz)
        let hPshift : HasTy S Ψ Φ (.nat :: Γ) (.app P.shift (.var 0)) (.univ l) :=
          .app (.wk hP (.nat E.wf)) (.var (.cons (.nat E.wf)) rfl)
        let hPss : HasTy S Ψ Φ (.app P.shift (.var 0) :: .nat :: Γ)
            (.app P.shift.shift (.natAdd (.var 1) (.natLit 1))) (.univ l) :=
          .app (.wk (.wk hP (.nat E.wf)) hPshift)
            (.natAdd (.var (.cons hPshift) rfl) (.natLit 1 (.cons hPshift)))
        let sTy := Tm.pi .nat (.pi (.app P.shift (.var 0))
          (.app P.shift.shift (.natAdd (.var 1) (.natLit 1))))
        let hsTy : HasTy S Ψ Φ Γ sTy (.univ l) :=
          .pi (liftUniv (Nat.zero_le l) hl (.nat E.wf)) (.pi hPshift hPss)
        let ⟨hs⟩ ← ops.check E s sTy (.small hl hsTy)
        let ⟨hn⟩ ← ops.check E n .nat natTy
        return ⟨.app P n, .small hl (.app hP hn), .natElim hP hz hs hn⟩
      else .error "natElim motive level exceeds maxLevel"
    | _, _ => .error "natElim motive must have type nat -> U_l"
  | .le x y => do
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let ⟨hx⟩ ← ops.check E x .nat natTy
    let ⟨hy⟩ ← ops.check E y .nat natTy
    return ⟨.univ 0, TyOrTop.ofUniv E (by decide), .le hx hy⟩
  | .leRefl x y => do
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let ⟨hx⟩ ← ops.check E x .nat natTy
    let ⟨hy⟩ ← ops.check E y .nat natTy
    let nc := buildNatConv ops E (Tm.numAtoms (Tm.toNum x) ++ Tm.numAtoms (Tm.toNum y))
    if hat : atMost nc.conv (Tm.toNum x) (Tm.toNum y) = true then
      return ⟨.le x y, .small (by decide) (.le hx hy), .leRefl nc.conv nc.sound hx hy hat⟩
    else .error "leRefl: order does not hold by normal-form counting"
  | .leBound x y p => do
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let ⟨hx⟩ ← ops.check E x .nat natTy
    let ⟨hy⟩ ← ops.check E y .nat natTy
    let infP ← ops.infer E p
    let rP ← whnfTy ops E infP.hty
    match rP.ty, rP.eq with
    | .le a b, heqP =>
      let hp : HasTy S Ψ Φ Γ p (.le a b) := heqP.convTy infP.htm
      let atoms := Tm.numAtoms (Tm.toNum x) ++ Tm.numAtoms (Tm.toNum y) ++
                   Tm.numAtoms (Tm.toNum a) ++ Tm.numAtoms (Tm.toNum b)
      let nc := buildNatConv ops E atoms
      if hat : atMost nc.conv (.add (Tm.toNum x) (Tm.toNum b)) (.add (Tm.toNum y) (Tm.toNum a)) = true then
        return ⟨.le x y, .small (by decide) (.le hx hy), .leBound nc.conv nc.sound hp hx hy hat⟩
      else .error "leBound: order bound does not follow by counting"
    | _, _ => .error "leBound: argument is not an order proof"
  | .leAdd p q => do
    let infP ← ops.infer E p
    let infQ ← ops.infer E q
    let rP ← whnfTy ops E infP.hty
    let rQ ← whnfTy ops E infQ.hty
    match rP.ty, rP.eq, rQ.ty, rQ.eq with
    | .le a b, heqP, .le c d, heqQ =>
      let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
      let ⟨ha⟩ ← ops.check E a .nat natTy
      let ⟨hb⟩ ← ops.check E b .nat natTy
      let ⟨hc⟩ ← ops.check E c .nat natTy
      let ⟨hd⟩ ← ops.check E d .nat natTy
      return ⟨.le (.natAdd a c) (.natAdd b d),
        .small (by decide) (.le (.natAdd ha hc) (.natAdd hb hd)),
        .leAdd (heqP.convTy infP.htm) (heqQ.convTy infQ.htm)⟩
    | _, _, _, _ => .error "leAdd: arguments must be order proofs"
  | .leMul p q => do
    let infP ← ops.infer E p
    let infQ ← ops.infer E q
    let rP ← whnfTy ops E infP.hty
    let rQ ← whnfTy ops E infQ.hty
    match rP.ty, rP.eq, rQ.ty, rQ.eq with
    | .le a b, heqP, .le c d, heqQ =>
      let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
      let ⟨ha⟩ ← ops.check E a .nat natTy
      let ⟨hb⟩ ← ops.check E b .nat natTy
      let ⟨hc⟩ ← ops.check E c .nat natTy
      let ⟨hd⟩ ← ops.check E d .nat natTy
      return ⟨.le (.natAdd (.natMul a d) (.natMul b c)) (.natAdd (.natMul a c) (.natMul b d)),
        .small (by decide) (.le (.natAdd (.natMul ha hd) (.natMul hb hc))
          (.natAdd (.natMul ha hc) (.natMul hb hd))),
        .leMul (heqP.convTy infP.htm) (heqQ.convTy infQ.htm)⟩
    | _, _, _, _ => .error "leMul: arguments must be order proofs"
  | .leScale n p => do
    let natTy : TyOrTop S Ψ Φ Γ .nat := .small (by decide) (.nat E.wf)
    let ⟨hn⟩ ← ops.check E n .nat natTy
    let infP ← ops.infer E p
    let rP ← whnfTy ops E infP.hty
    match rP.ty, rP.eq with
    | .le a b, heqP =>
      let ⟨ha⟩ ← ops.check E a .nat natTy
      let ⟨hb⟩ ← ops.check E b .nat natTy
      return ⟨.le (.natMul n a) (.natMul n b),
        .small (by decide) (.le (.natMul hn ha) (.natMul hn hb)),
        .leScale hn (heqP.convTy infP.htm)⟩
    | _, _ => .error "leScale: second argument must be an order proof"
  | .leRefute p A => do
    let iA ← ops.inferTy E A
    let infP ← ops.infer E p
    let rP ← whnfTy ops E infP.hty
    match rP.ty, rP.eq with
    | .le x y, heqP =>
      let nc := buildNatConv ops E (Tm.numAtoms (Tm.toNum x) ++ Tm.numAtoms (Tm.toNum y))
      if href : refuted nc.conv (Tm.toNum x) (Tm.toNum y) = true then
        return ⟨A, .small iA.hle iA.htm, .leRefute nc.conv nc.sound (heqP.convTy infP.htm) href iA.htm⟩
      else .error "leRefute: order is not refuted"
    | _, _ => .error "leRefute: argument is not an order proof"
  | .bool => return ⟨.univ 0, TyOrTop.ofUniv E (by decide), .bool E.wf⟩
  | .btrue => return ⟨.bool, .small (by decide) (.bool E.wf), .btrue E.wf⟩
  | .bfalse => return ⟨.bool, .small (by decide) (.bool E.wf), .bfalse E.wf⟩
  | .boolElim P t f b => do
    let boolTy : TyOrTop S Ψ Φ Γ .bool := .small (by decide) (.bool E.wf)
    let infP ← ops.infer E P
    let rP ← whnfTy ops E infP.hty
    match rP.ty, rP.eq with
    | .pi .bool (.univ l), heqP =>
      if hl : l ≤ maxLevel then
        let hP : HasTy S Ψ Φ Γ P (.pi .bool (.univ l)) := heqP.convTy infP.htm
        let ⟨ht⟩ ← ops.check E t (.app P .btrue) (.small hl (.app hP (.btrue E.wf)))
        let ⟨hf⟩ ← ops.check E f (.app P .bfalse) (.small hl (.app hP (.bfalse E.wf)))
        let ⟨hb⟩ ← ops.check E b .bool boolTy
        return ⟨.app P b, .small hl (.app hP hb), .boolElim hP ht hf hb⟩
      else .error "boolElim motive level exceeds maxLevel"
    | _, _ => .error "boolElim motive must have type bool -> U_l"
  | .u32 => return ⟨.univ 0, TyOrTop.ofUniv E (by decide), .u32 E.wf⟩
  | .u32Lit n => return ⟨.u32, .small (by decide) (.u32 E.wf), .u32Lit n E.wf⟩
  | .idTy A a b => do
    let iA ← ops.inferTy E A
    let ⟨ha⟩ ← ops.check E a A (.small iA.hle iA.htm)
    let ⟨hb⟩ ← ops.check E b A (.small iA.hle iA.htm)
    return ⟨.univ iA.lvl, TyOrTop.ofUniv E iA.hle, .idTy iA.htm ha hb⟩
  | .idRefl A a => do
    let iA ← ops.inferTy E A
    let ⟨ha⟩ ← ops.check E a A (.small iA.hle iA.htm)
    return ⟨.idTy A a a, .small iA.hle (.idTy iA.htm ha ha), .idRefl iA.htm ha⟩
  | .idElim A a P d b p => do
    let iA ← ops.inferTy E A
    let hATy : TyOrTop S Ψ Φ Γ A := .small iA.hle iA.htm
    let ⟨ha⟩ ← ops.check E a A hATy
    let ⟨hb⟩ ← ops.check E b A hATy
    let hId : HasTy S Ψ Φ Γ (.idTy A a b) (.univ iA.lvl) := .idTy iA.htm ha hb
    let ⟨hp⟩ ← ops.check E p (.idTy A a b) (.small iA.hle hId)
    let infP ← ops.infer E P
    let rP ← whnfTy ops E infP.hty
    match rP.ty with
    | .pi _ (.pi _ (.univ l')) =>
      if hl' : l' ≤ maxLevel then
        let pTyExpected := Tm.pi A (.pi (.idTy A.shift a.shift (.var 0)) (.univ l'))
        let iPTy ← ops.inferTy E pTyExpected
        let ⟨ePTy⟩ ← ops.convTy E (.small iPTy.hle iPTy.htm) rP.hty
        let hP : HasTy S Ψ Φ Γ P pTyExpected := ePTy.symm.convTy (rP.eq.convTy infP.htm)
        let hPaa : HasTy S Ψ Φ Γ (.app (.app P a) (.idRefl A a)) (.univ l') :=
          .app (hasTy_app_idMotive hP ha) (.idRefl iA.htm ha)
        let ⟨hd⟩ ← ops.check E d (.app (.app P a) (.idRefl A a)) (.small hl' hPaa)
        let hPbp : HasTy S Ψ Φ Γ (.app (.app P b) p) (.univ l') :=
          .app (hasTy_app_idMotive hP hb) hp
        return ⟨.app (.app P b) p, .small hl' hPbp, .idElim iA.htm ha hP hd hb hp⟩
      else .error "idElim motive level exceeds maxLevel"
    | _ => .error "idElim motive has wrong type"
  | .data d ps =>
    match hd : S[d]? with
    | some (.dataDecl decl) =>
      if hdl : decl.level ≤ maxLevel then do
        let ⟨hps⟩ ← checkTms ops E ps decl.params
        return ⟨.univ decl.level, TyOrTop.ofUniv E hdl, .data hd hps⟩
      else .error "data declaration level exceeds maxLevel"
    | _ => .error s!"unknown data type {d}"
  | .ctor d c ps args =>
    match hd : S[d]? with
    | some (.dataDecl decl) =>
      if hdl : decl.level ≤ maxLevel then
        match hc : decl.ctors[c]? with
        | some cdecl =>
          match splitTmList cdecl.nonRec.length args with
          | some ⟨(nrArgs, recArgs), hsplit⟩ => do
            let ⟨hps⟩ ← checkTms ops E ps decl.params
            let hD : HasTy S Ψ Φ Γ (.data d ps) (.univ decl.level) := .data hd hps
            let ⟨hnr⟩ ← checkTms ops E nrArgs (instParams ps cdecl.nonRec)
            let ⟨hrs⟩ ← checkRecArgs ops E (.data d ps) (.small hdl hD) recArgs cdecl.numRec
            return ⟨.data d ps, .small hdl hD, hsplit ▸ .ctor hd hc hps hnr hrs⟩
          | none => .error "ctor: not enough arguments"
        | none => .error s!"unknown constructor {c} of data {d}"
      else .error "data declaration level exceeds maxLevel"
    | _ => .error s!"unknown data type {d}"
  | .dataElim d ps P ms t =>
    match hd : S[d]? with
    | some (.dataDecl decl) =>
      if hdl : decl.level ≤ maxLevel then do
        let ⟨hps⟩ ← checkTms ops E ps decl.params
        let hD : HasTy S Ψ Φ Γ (.data d ps) (.univ decl.level) := .data hd hps
        let infP ← ops.infer E P
        let rP ← whnfTy ops E infP.hty
        match rP.ty with
        | .pi _ (.univ l) =>
          if hl : l ≤ maxLevel then
            let pTyExpected := Tm.pi (.data d ps) (.univ l)
            let iPTy ← ops.inferTy E pTyExpected
            let ⟨ePTy⟩ ← ops.convTy E (.small iPTy.hle iPTy.htm) rP.hty
            let hP : HasTy S Ψ Φ Γ P pTyExpected := ePTy.symm.convTy (rP.eq.convTy infP.htm)
            let ⟨hms⟩ ← checkMethods ops E d ps P decl.ctors 0 ms
            let ⟨ht⟩ ← ops.check E t (.data d ps) (.small hdl hD)
            return ⟨.app P t, .small hl (.app hP ht), .dataElim hd hps hP hms ht⟩
          else .error "dataElim motive level exceeds maxLevel"
        | _ => .error "dataElim motive must have type data -> U_l"
      else .error "data declaration level exceeds maxLevel"
    | _ => .error s!"unknown data type {d}"
  | .pair _ _ => .error "cannot infer type of pair (checking mode required)"
  | .plam _ => .error "cannot infer type of path lambda (checking mode required)"
  | .split _ _ _ _ => .error "cannot infer type of system split (checking mode required)"
  | .abort => .error "cannot infer type of abort (checking mode required)"

def checkStep {S Ψ Φ Γ} (ops : Ops S) (E : KCtx S Ψ Φ Γ) (t A : Tm)
    (hA : TyOrTop S Ψ Φ Γ A) : Except String (PLift (HasTy S Ψ Φ Γ t A)) :=
  match t with
  | .lam D body => do
    let rA ← whnfTy ops E hA
    match rA.ty, rA.hty, rA.eq with
    | .pi D' B, .small (l := l) hl hPi, heqPi =>
      let iD ← ops.inferTy E D
      let ⟨eD⟩ ← ops.convTy E (.small iD.hle iD.htm) (.small hl (.piDom hPi))
      let hB : HasTy S Ψ Φ (D :: Γ) B (.univ l) :=
        match eD with
        | .refl _ => .piCod hPi
        | .small _ e => .ctxConv (.piCod hPi) (.symm e)
      let ⟨hbody⟩ ← ops.check (E.ext iD.hle iD.htm) body B (.small hl hB)
      let l' := max iD.lvl l
      have hl' : l' ≤ maxLevel := Nat.max_le.2 ⟨iD.hle, hl⟩
      let hPiD : HasTy S Ψ Φ Γ (.pi D B) (.univ l') :=
        .pi (liftUniv (Nat.le_max_left _ _) hl' iD.htm)
            (liftUniv (Nat.le_max_right _ _) hl' hB)
      let hlam : HasTy S Ψ Φ Γ (.lam D body) (.pi D B) := .lam hPiD hbody
      let ⟨ePi⟩ ← ops.convTy E (.small hl' hPiD) (.small hl hPi)
      return ⟨heqPi.symm.convTy (ePi.convTy hlam)⟩
    | _, _, _ => .error "lambda checked against non-Pi type"
  | .pair a b => do
    let rA ← whnfTy ops E hA
    match rA.ty, rA.hty, rA.eq with
    | .sigma D B, .small hl hSg, heqSg =>
      let ⟨ha⟩ ← ops.check E a D (.small hl (.sigmaDom hSg))
      let hBa : HasTy S Ψ Φ Γ (B.inst a) (.univ _) := .inst (.sigmaCod hSg) ha
      let ⟨hb⟩ ← ops.check E b (B.inst a) (.small hl hBa)
      return ⟨heqSg.symm.convTy (.pair hSg ha hb)⟩
    | _, _, _ => .error "pair checked against non-Sigma type"
  | .plam body => do
    let rA ← whnfTy ops E hA
    match rA.ty, rA.hty, rA.eq with
    | .path D _ _, .small hl hPath, heqP =>
      let ⟨hbody⟩ ← ops.check E.dshift body D (.small hl (.pathLine hPath))
      let hD0 : HasTy S Ψ Φ Γ (D.dinst .zero) (.univ _) := .dinst (.pathLine hPath) trivial
      let hD1 : HasTy S Ψ Φ Γ (D.dinst .one) (.univ _) := .dinst (.pathLine hPath) trivial
      let ⟨e0⟩ ← ops.conv E (.small hl hD0) (.dinst hbody trivial) (.pathLeft hPath)
      let ⟨e1⟩ ← ops.conv E (.small hl hD1) (.dinst hbody trivial) (.pathRight hPath)
      return ⟨heqP.symm.convTy (.plam hPath hbody e0 e1)⟩
    | .ipi D, .small hl hIpi, heqI =>
      let ⟨hbody⟩ ← ops.check E.dshift body D (.small hl (.ipiBody hIpi))
      return ⟨heqI.symm.convTy (.ilam hIpi hbody)⟩
    | _, _, _ => .error "plam checked against non-Path/IPi type"
  | .split φ u1 ψ u2 =>
    match A, hA with
    | A, .small hl hAs => do
      let ⟨hφ⟩ ← checkIScoped Ψ φ
      let ⟨hψ⟩ ← checkIScoped Ψ ψ
      let ⟨hor⟩ ← checkEntails Φ (.or φ ψ)
      let E1 := E.restrict (cof_scoped E.hΦ hφ) (ent_cof_left Φ φ)
      let E2 := E.restrict (cof_scoped E.hΦ hψ) (ent_cof_left Φ ψ)
      let hA1 : TyOrTop S Ψ (cof Φ φ) Γ A :=
        .small hl (.restrict (cof_scoped E.hΦ hφ) (ent_cof_left Φ φ) hAs)
      let hA2 : TyOrTop S Ψ (cof Φ ψ) Γ A :=
        .small hl (.restrict (cof_scoped E.hΦ hψ) (ent_cof_left Φ ψ) hAs)
      let ⟨hu1⟩ ← ops.check E1 u1 A hA1
      let ⟨hu2⟩ ← ops.check E2 u2 A hA2
      let h12Sc := cof_scoped (cof_scoped E.hΦ hφ) hψ
      let h12L : I.Entails (cof (cof Φ φ) ψ) (cof Φ φ) := ent_cof_left (cof Φ φ) ψ
      let h12R : I.Entails (cof (cof Φ φ) ψ) (cof Φ ψ) :=
        entails_iff.2 fun _ _ h =>
          eval_cof_one.2 ⟨(eval_cof_one.1 ((eval_cof_one.1 h).1)).1, (eval_cof_one.1 h).2⟩
      let E12 := E1.restrict h12Sc h12L
      let hA12 := hA1.restrict h12Sc h12L
      let ⟨e12⟩ ← ops.conv E12 hA12 (.restrict h12Sc h12L hu1) (.restrict h12Sc h12R hu2)
      return ⟨.split hφ hψ hor hAs hu1 hu2 e12⟩
    | _, .top _ => .error "split cannot have top universe type U_4"
  | .abort =>
    match A, hA with
    | _, .small _ hAs => do
      let ⟨h0⟩ ← checkEntails Φ .zero
      return ⟨.abort h0 hAs⟩
    | _, .top _ => .error "abort cannot have top universe type U_4"
  | t => do
    let inf ← ops.infer E t
    match inf.ty, A, inf.htm with
    | .univ l1, .univ l2, htm =>
      if hle : l1 ≤ l2 then
        if hmax : l2 ≤ maxLevel then
          return ⟨liftUniv hle hmax htm⟩
        else .error "universe level exceeds maxLevel"
      else .error s!"universe level mismatch: U_{l1} is not a subtype of U_{l2}"
    | _, _, _ =>
      let ⟨heq⟩ ← ops.convTy E inf.hty hA
      return ⟨heq.convTy inf.htm⟩

/-! ## Tying the fuel-bounded recursion knot -/

def runOps (S : Sig) : Nat → Ops S
  | 0 =>
    { infer := fun _ _ => .error "out of fuel (infer)"
      inferTy := fun _ _ => .error "out of fuel (inferTy)"
      check := fun _ _ _ _ => .error "out of fuel (check)"
      whnf := fun _ _ => .error "out of fuel (whnf)"
      conv := fun _ _ _ _ => .error "out of fuel (conv)"
      convNe := fun _ _ _ _ => .error "out of fuel (convNe)"
      convTy := fun _ _ _ => .error "out of fuel (convTy)" }
  | fuel + 1 =>
    let ops := runOps S fuel
    { infer := inferStep ops
      inferTy := inferTyStep ops
      check := checkStep ops
      whnf := whnfStep ops
      conv := convStep ops
      convNe := convNeStep ops
      convTy := convTyStep ops }

/-! ## Checking telescopes, declarations, and units -/

def checkTele {S : Sig} (ops : Ops S) {Γ : Ctx} (E : KCtx S 0 .one Γ)
    (l : Nat) (hl : l ≤ maxLevel) : (Δ : List Tm) →
    Except String (PLift (WfTele S Γ Δ l))
  | [] => return ⟨.nil E.wf⟩
  | T :: Δ => do
    let iT ← ops.inferTy E T
    if hle : iT.lvl ≤ l then
      let hT := liftUniv hle hl iT.htm
      let ⟨hΔ⟩ ← checkTele ops (E.ext hl hT) l hl Δ
      return ⟨.cons hT hΔ⟩
    else .error "telescope type universe exceeds declared level"

def checkCtors {S : Sig} (ops : Ops S) {Γ : Ctx} (E : KCtx S 0 .one Γ)
    (l : Nat) (hl : l ≤ maxLevel) : (cs : List CtorDecl) →
    Except String (PLift (∀ c ∈ cs, WfTele S Γ c.nonRec l))
  | [] => return ⟨fun _ h => by cases h⟩
  | c :: rest => do
    let ⟨hc⟩ ← checkTele ops E l hl c.nonRec
    let ⟨hrest⟩ ← checkCtors ops E l hl rest
    return ⟨fun c' hmem => (List.mem_cons.1 hmem).elim (· ▸ hc) (hrest c')⟩

private theorem wf_pushTele {S : Sig} {Γ : Ctx} {Δ : List Tm} {l : Nat}
    (h : WfTele S Γ Δ l) : Wf S 0 .one (pushTele Γ Δ) := by
  induction h with
  | nil hwf => exact hwf
  | cons _ _ ih => exact ih

private theorem hlvls_pushTele {S : Sig} {Γ : Ctx} {Δ : List Tm} {l : Nat}
    (hl : l ≤ maxLevel) (lvls : List Nat)
    (hlv : ∀ x A, Γ.lookup x = some A → ∃ l', lvls[x]? = some l' ∧ l' ≤ maxLevel ∧ HasTy S 0 .one Γ A (.univ l'))
    (h : WfTele S Γ Δ l) :
    ∀ x A, (pushTele Γ Δ).lookup x = some A →
      ∃ l', (List.replicate Δ.length l ++ lvls)[x]? = some l' ∧ l' ≤ maxLevel ∧
        HasTy S 0 .one (pushTele Γ Δ) A (.univ l') := by
  induction h generalizing lvls with
  | nil _ => exact hlv
  | @cons Γ' T Δ' l hT _ ih =>
    have hlv' : ∀ x A, Ctx.lookup (T :: Γ') x = some A →
        ∃ l', (l :: lvls)[x]? = some l' ∧ l' ≤ maxLevel ∧ HasTy S 0 .one (T :: Γ') A (.univ l') := by
      intro x A hx
      cases x with
      | zero =>
        simp only [Ctx.lookup, Option.some.injEq] at hx; subst hx
        exact ⟨l, rfl, hl, .wk hT hT⟩
      | succ x =>
        simp only [Ctx.lookup, Option.map_eq_some_iff] at hx
        obtain ⟨B, hB, rfl⟩ := hx
        obtain ⟨l', hl', hle', hty'⟩ := hlv x B hB
        exact ⟨l', hl', hle', .wk hty' hT⟩
    have hres := ih hl (l :: lvls) hlv'
    have hrep : ∀ n, List.replicate (n + 1) l ++ lvls = List.replicate n l ++ (l :: lvls) := fun n => by
      induction n with
      | zero => rfl
      | succ n ihn =>
        calc List.replicate (n + 2) l ++ lvls
            = l :: (List.replicate (n + 1) l ++ lvls) := by simp [List.replicate_succ]
          _ = l :: (List.replicate n l ++ (l :: lvls)) := by rw [ihn]
          _ = List.replicate (n + 1) l ++ (l :: lvls) := by simp [List.replicate_succ]
    simpa [List.length_cons, hrep Δ'.length] using hres

def pushKCtx {S : Sig} {Γ : Ctx} {Δ : List Tm} {l : Nat}
    (E : KCtx S 0 .one Γ) (hl : l ≤ maxLevel) (h : WfTele S Γ Δ l) :
    KCtx S 0 .one (pushTele Γ Δ) :=
  ⟨wf_pushTele h, trivial, List.replicate Δ.length l ++ E.lvls,
    hlvls_pushTele hl E.lvls E.hlvls h⟩

def checkDecl (fuel : Nat) (S : Sig) (d : Decl) : Except String (PLift (WfDecl S d)) :=
  let ops := runOps S fuel
  let E := KCtx.empty (S := S)
  match d with
  | .defDecl ty lvl body _ =>
    if hlvl : lvl ≤ maxLevel then do
      let iTy ← ops.inferTy E ty
      if hle : iTy.lvl ≤ lvl then
        let hty := liftUniv hle hlvl iTy.htm
        let ⟨hbody⟩ ← ops.check E body ty (.small hlvl hty)
        return ⟨.defDecl hlvl hty hbody⟩
      else .error "definition type universe exceeds declared level"
    else .error "definition level exceeds maxLevel"
  | .dataDecl dd =>
    if hlvl : dd.level ≤ maxLevel then do
      let ⟨hp⟩ ← checkTele ops E dd.level hlvl dd.params
      let Ep := pushKCtx E hlvl hp
      let ⟨hc⟩ ← checkCtors ops Ep dd.level hlvl dd.ctors
      return ⟨.dataDecl ⟨hlvl, hp, hc⟩⟩
    else .error "data declaration level exceeds maxLevel"

private def checkUnitAux (fuel : Nat) (acc : Sig) (hacc : WfUnit acc) :
    (rest : Sig) → Except String (PLift (WfUnit (acc ++ rest)))
  | [] => return ⟨by simpa using hacc⟩
  | d :: rest => do
    let ⟨hd⟩ ← checkDecl fuel acc d
    let ⟨hrest⟩ ← checkUnitAux fuel (acc ++ [d]) (.snoc hacc hd) rest
    return ⟨by simpa [List.append_assoc] using hrest⟩

/-- Check an entire F1 unit `S` with the given fuel bound, returning a derivation `WfUnit S`. -/
def checkUnit (fuel : Nat) (S : Sig) : Except String (PLift (WfUnit S)) :=
  checkUnitAux fuel [] .nil S

/-- Check a closed term `t` against a closed type `A` in an already-checked unit `S`. -/
def checkClosed (fuel : Nat) (S : Sig) (t A : Tm) :
    Except String (PLift (HasTy S 0 .one [] t A)) := do
  let ops := runOps S fuel
  let E := KCtx.empty (S := S)
  let iA ← ops.inferTy E A
  ops.check E t A (.small iA.hle iA.htm)

/-! ## T2 and combined T1 + T2 goal theorems -/

/-- T2: Every unit accepted by `checkUnit` has a derivation `WfUnit S` in the F1 rules. -/
theorem checkUnit_sound {fuel : Nat} {S : Sig} {h : PLift (WfUnit S)}
    (_ : checkUnit fuel S = .ok h) : WfUnit S :=
  h.down

/-- Goal theorem (T1 + T2): if the F1 checker accepts a unit `S`, then no closed term in `S`
    proves `1 ≤ 0`. -/
theorem checker_consistent {fuel : Nat} {S : Sig} {h : PLift (WfUnit S)}
    (hok : checkUnit fuel S = .ok h) (t : Tm) :
    ¬ HasTy S 0 .one [] t (.le (.natLit 1) (.natLit 0)) :=
  consistent_le (checkUnit_sound hok) t

/-- Variant of `checker_consistent` phrased with `.isOk = true`. -/
theorem checker_consistent_ok {fuel : Nat} {S : Sig}
    (hok : (checkUnit fuel S).isOk = true) (t : Tm) :
    ¬ HasTy S 0 .one [] t (.le (.natLit 1) (.natLit 0)) := by
  cases h : checkUnit fuel S with
  | error e => simp [h, Except.isOk, Except.toBool] at hok
  | ok p => exact checker_consistent h t

/-- If the F1 checker accepts a unit `S`, no closed term in `S` has type `(A : U₀) → A`. -/
theorem checker_consistent_all {fuel : Nat} {S : Sig} {h : PLift (WfUnit S)}
    (hok : checkUnit fuel S = .ok h) (t : Tm) :
    ¬ HasTy S 0 .one [] t (.pi (.univ 0) (.var 0)) :=
  consistent_all (checkUnit_sound hok) t

/-- If the F1 checker accepts a unit `S`, no closed term in `S` inhabits an empty data type. -/
theorem checker_consistent_empty {fuel : Nat} {S : Sig} {h : PLift (WfUnit S)}
    (hok : checkUnit fuel S = .ok h) {d : Nat}
    (hd : S[d]? = some (.dataDecl emptyDataDecl)) (t : Tm) :
    ¬ HasTy S 0 .one [] t (.data d .tnil) :=
  consistent_empty (checkUnit_sound hok) hd t

end LyrenSoundness.F1
