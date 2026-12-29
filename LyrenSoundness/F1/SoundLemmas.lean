import LyrenSoundness.F1.Interp

/-!
# F1 semantic judgments and helper lemmas

Defines semantic well-formedness (`SemUnit`, `SemWf`, `SemTy`, `SemEq`, `SemTms`, `SemRecArgs`,
`SemMethods`) with `StateRef` invariance (simultaneously covering signature extension, interval
refinement, and agreement on bound context variables), defensive-check inversion lemmas,
no-confusion, standalone CHM Kan computation lemmas, and inductive method/eliminator lemmas.
-/

namespace LyrenSoundness.F1

open KubusCore KubusCore.Meta
open LyrenSoundness.SetModel

attribute [local instance] Classical.propDecidable

/-! ## Semantic environments and judgments -/

/-- Term environment satisfies context `Γ` at `(σ, ρ)`. -/
def EnvOK (σ : SigEnv) (ρ : Nat → I.M4) : Ctx → (Nat → V) → Prop
  | [], _ => True
  | A :: Γ, γ => EnvOK σ ρ Γ (fun n => γ (n + 1)) ∧ γ 0 ∈ El (interp σ A ρ (fun n => γ (n + 1)))

/-- Two term environments agree on all variables bound in `Γ`. -/
def EnvEq : Ctx → (Nat → V) → (Nat → V) → Prop
  | [], _, _ => True
  | _ :: Γ, γ₁, γ₂ => γ₁ 0 = γ₂ 0 ∧ EnvEq Γ (fun n => γ₁ (n + 1)) (fun n => γ₂ (n + 1))

theorem envEq_refl (Γ : Ctx) (γ : Nat → V) : EnvEq Γ γ γ := by
  induction Γ generalizing γ with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl, ih _⟩

theorem envEq_dshift (Γ : Ctx) (γ₁ γ₂ : Nat → V) : EnvEq Γ.dshift γ₁ γ₂ ↔ EnvEq Γ γ₁ γ₂ := by
  induction Γ generalizing γ₁ γ₂ with
  | nil => rfl
  | cons _ _ ih => exact and_congr_right fun _ => ih _ _

theorem envOK_dshift (σ : SigEnv) (ρ : Nat → I.M4) (v : I.M4) (Γ : Ctx) (γ : Nat → V) :
    EnvOK σ (extI ρ v) Γ.dshift γ ↔ EnvOK σ ρ Γ γ := by
  induction Γ generalizing γ with
  | nil => rfl
  | cons A Γ ih =>
    simp only [Ctx.dshift, List.map_cons, EnvOK, interp_dshift]
    exact and_congr_left' (ih (fun n => γ (n + 1)))

/-- Simultaneous state refinement: both `σ, σ'` extend `interpSig S`, `ρ'` refines `ρ`,
    and `γ, γ'` agree on all variables in `Γ`. -/
def StateRef (S : Sig) (Γ : Ctx) (σ : SigEnv) (ρ : Nat → I.M4) (γ : Nat → V)
    (σ' : SigEnv) (ρ' : Nat → I.M4) (γ' : Nat → V) : Prop :=
  SigExtends (interpSig S) σ S.length ∧
  SigExtends (interpSig S) σ' S.length ∧
  Refines ρ ρ' ∧
  EnvEq Γ γ γ'

theorem stateRef_refl {S : Sig} {Γ : Ctx} {σ : SigEnv} {ρ : Nat → I.M4} {γ : Nat → V}
    (hσ : SigExtends (interpSig S) σ S.length) (hρ : K3Asg ρ) :
    StateRef S Γ σ ρ γ σ ρ γ :=
  ⟨hσ, hσ, refines_refl hρ, envEq_refl Γ γ⟩

theorem stateRef_extE {S : Sig} {Γ : Ctx} {A : Tm} {σ σ' : SigEnv} {ρ ρ' : Nat → I.M4}
    {γ γ' : Nat → V} {x : V} (h : StateRef S Γ σ ρ γ σ' ρ' γ') :
    StateRef S (A :: Γ) σ ρ (extE γ x) σ' ρ' (extE γ' x) :=
  ⟨h.1, h.2.1, h.2.2.1, ⟨rfl, h.2.2.2⟩⟩

theorem stateRef_extI {S : Sig} {Γ : Ctx} {σ σ' : SigEnv} {ρ ρ' : Nat → I.M4}
    {γ γ' : Nat → V} {v v' : I.M4} (h : StateRef S Γ σ ρ γ σ' ρ' γ')
    (hv : isK3 v) (hv' : isK3 v') (hvv : RefinesVal v v') :
    StateRef S Γ.dshift σ (extI ρ v) γ σ' (extI ρ' v') γ' :=
  ⟨h.1, h.2.1, h.2.2.1.extI hv hv' hvv, (envEq_dshift Γ γ γ').2 h.2.2.2⟩

/-- Semantic well-formedness of a context under `(S, Φ)`. -/
def SemWf (S : Sig) (Φ : I) : Ctx → Prop
  | [] => True
  | A :: Γ =>
      SemWf S Φ Γ ∧
      ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
        EnvOK σ ρ Γ γ →
        TyCode (interp σ A ρ γ) ∧
        ∀ σ' ρ' γ', StateRef S Γ σ ρ γ σ' ρ' γ' → interp σ A ρ γ = interp σ' A ρ' γ'

/-- Semantic typing judgment in F1. -/
def SemTy (S : Sig) (Φ : I) (Γ : Ctx) (t A : Tm) : Prop :=
  SemWf S Φ Γ ∧
  ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
    EnvOK σ ρ Γ γ →
    TyCode (interp σ A ρ γ) ∧
    interp σ t ρ γ ∈ El (interp σ A ρ γ) ∧
    ∀ σ' ρ' γ', StateRef S Γ σ ρ γ σ' ρ' γ' →
      interp σ t ρ γ = interp σ' t ρ' γ' ∧ interp σ A ρ γ = interp σ' A ρ' γ'

/-- Semantic equality judgment in F1. -/
def SemEq (S : Sig) (Φ : I) (Γ : Ctx) (t u A : Tm) : Prop :=
  SemWf S Φ Γ ∧
  ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
    EnvOK σ ρ Γ γ →
    TyCode (interp σ A ρ γ) ∧
    interp σ t ρ γ ∈ El (interp σ A ρ γ) ∧
    interp σ u ρ γ ∈ El (interp σ A ρ γ) ∧
    interp σ t ρ γ = interp σ u ρ γ ∧
    ∀ σ' ρ' γ', StateRef S Γ σ ρ γ σ' ρ' γ' →
      interp σ t ρ γ = interp σ' t ρ' γ' ∧
      interp σ u ρ γ = interp σ' u ρ' γ' ∧
      interp σ A ρ γ = interp σ' A ρ' γ'

/-- Semantic telescope typing: `ts` inhabits `Δ` and is `StateRef`-invariant. -/
def SemTms (S : Sig) (Φ : I) (Γ : Ctx) (ts : TmList) (Δ : List Tm) : Prop :=
  SemWf S Φ Γ ∧
  ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
    EnvOK σ ρ Γ γ →
    listV (interpList σ ts ρ γ) ∈ teleSet σ ρ Δ γ ∧
    ∀ σ' ρ' γ', StateRef S Γ σ ρ γ σ' ρ' γ' →
      interpList σ ts ρ γ = interpList σ' ts ρ' γ'

/-- Semantic recursive-argument typing. -/
def SemRecArgs (S : Sig) (Φ : I) (Γ : Ctx) (rs : TmList) (m : Nat) (D : Tm) : Prop :=
  SemWf S Φ Γ ∧
  ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
    EnvOK σ ρ Γ γ →
    (interpList σ rs ρ γ).length = m ∧
    (∀ r ∈ interpList σ rs ρ γ, r ∈ El (interp σ D ρ γ)) ∧
    ∀ σ' ρ' γ', StateRef S Γ σ ρ γ σ' ρ' γ' →
      interpList σ rs ρ γ = interpList σ' rs ρ' γ'

/-- Semantic method-list typing. -/
def SemMethods (S : Sig) (Φ : I) (Γ : Ctx) (d : Nat) (ps : TmList) (P : Tm)
    (ctors : List CtorDecl) (base : Nat) (ms : TmList) : Prop :=
  SemWf S Φ Γ ∧
  ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
    EnvOK σ ρ Γ γ →
    (interpList σ ms ρ γ).length = ctors.length ∧
    (∀ i cdecl, ctors[i]? = some cdecl →
      (interpList σ ms ρ γ).getD i ZF.empty ∈
        El (interp σ (methodType d (base + i) ps cdecl P) ρ γ)) ∧
    ∀ σ' ρ' γ', StateRef S Γ σ ρ γ σ' ρ' γ' →
      interpList σ ms ρ γ = interpList σ' ms ρ' γ'

/-- Semantic equality of telescope argument lists. -/
def SemEqTms (S : Sig) (Φ : I) (Γ : Ctx) (ts us : TmList) (Δ : List Tm) : Prop :=
  SemTms S Φ Γ ts Δ ∧ SemTms S Φ Γ us Δ ∧
  ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
    EnvOK σ ρ Γ γ → interpList σ ts ρ γ = interpList σ us ρ γ

/-- Semantic equality of recursive argument lists. -/
def SemEqRecArgs (S : Sig) (Φ : I) (Γ : Ctx) (rs rs' : TmList) (m : Nat) (D : Tm) : Prop :=
  SemRecArgs S Φ Γ rs m D ∧ SemRecArgs S Φ Γ rs' m D ∧
  ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
    EnvOK σ ρ Γ γ → interpList σ rs ρ γ = interpList σ rs' ρ γ

/-- Semantic equality of method lists. -/
def SemEqMethods (S : Sig) (Φ : I) (Γ : Ctx) (d : Nat) (ps : TmList) (P : Tm)
    (ctors : List CtorDecl) (base : Nat) (ms ms' : TmList) : Prop :=
  SemMethods S Φ Γ d ps P ctors base ms ∧ SemMethods S Φ Γ d ps P ctors base ms' ∧
  ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
    EnvOK σ ρ Γ γ → interpList σ ms ρ γ = interpList σ ms' ρ γ

/-- Semantic soundness of a single declaration at index `k` in `S`. -/
def SemDeclAt (S : Sig) (k : Nat) (d : Decl) : Prop :=
  match d with
  | .defDecl ty lvl body _ =>
      lvl ≤ maxLevel ∧
      (∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ →
        interp σ ty ρ γ ∈ El (univC lvl) ∧
        interp σ body ρ γ ∈ El (interp σ ty ρ γ) ∧
        σ k = some (.defVal (interp σ body ρ γ))) ∧
      (∀ σ ρ γ σ' ρ' γ', StateRef S [] σ ρ γ σ' ρ' γ' →
        interp σ ty ρ γ = interp σ' ty ρ' γ' ∧
        interp σ body ρ γ = interp σ' body ρ' γ')
  | .dataDecl dd =>
      dd.level ≤ maxLevel ∧
      (∀ σ, SigExtends (interpSig S) σ S.length →
        ∃ ds : DataSem, σ k = some (.dataVal ds) ∧
          ds.nonRecLen = dd.ctors.map (·.nonRec.length) ∧
          (∀ ps, (ds.specOf ps).length = dd.ctors.length) ∧
          (∀ ps, SpecLists (ds.specOf ps)) ∧
          (∀ ρ γ ps, K3Asg ρ →
            listV ps ∈ teleSet σ ρ dd.params γ →
            (∀ p ∈ ps, p ∈ Vt dd.level) ∧
            (∀ p ∈ ds.specOf ps, p.1 ∈ Vt dd.level) ∧
            (∀ (c : Nat) (cdecl : CtorDecl), dd.ctors[c]? = some cdecl →
              (ds.specOf ps)[c]? = some (teleSet σ ρ cdecl.nonRec (extList γ ps), cdecl.numRec))))

/-- Semantic soundness of a unit `S`: every declaration in `S` is semantically sound. -/
def SemUnit (S : Sig) : Prop :=
  ∀ k d, S[k]? = some d → SemDeclAt S k d

/-! ## Basic context and judgment lemmas -/

theorem semWf_restrict {S : Sig} {Φ Φ' : I} {Γ : Ctx} (hent : I.Entails Φ' Φ)
    (h : SemWf S Φ Γ) : SemWf S Φ' Γ := by
  induction Γ with
  | nil => trivial
  | cons _ _ ih =>
    refine ⟨ih h.1, fun σ ρ γ hσ hρ hΦ' hγ => h.2 σ ρ γ hσ hρ (entails_iff.1 hent ρ hρ hΦ') hγ⟩

theorem semWf_dshift {S : Sig} {Φ : I} {Γ : Ctx} (h : SemWf S Φ Γ) :
    SemWf S Φ.shift Γ.dshift := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih =>
    refine ⟨ih h.1, fun σ ρ γ hσ hρ hΦs hγ => ?_⟩
    have hρtail : K3Asg (fun n => ρ (n + 1)) := fun n => hρ (n + 1)
    have hρeq : extI (fun n => ρ (n + 1)) (ρ 0) = ρ := by funext n; cases n <;> rfl
    have hΦs' : Φ.eval (fun n => ρ (n + 1)) = .one := by
      rw [← eval_shift_extI Φ (fun n => ρ (n + 1)) (ρ 0), hρeq]; exact hΦs
    have hγ' : EnvOK σ (fun n => ρ (n + 1)) Γ γ := by
      rw [← envOK_dshift σ (fun n => ρ (n + 1)) (ρ 0) Γ γ, hρeq]; exact hγ
    obtain ⟨hA, hAinv⟩ := h.2 σ (fun n => ρ (n + 1)) γ hσ hρtail hΦs' hγ'
    have hAd : interp σ A.dshift ρ γ = interp σ A (fun n => ρ (n + 1)) γ := by
      calc interp σ A.dshift ρ γ
          = interp σ A.dshift (extI (fun n => ρ (n + 1)) (ρ 0)) γ := by rw [hρeq]
        _ = interp σ A (fun n => ρ (n + 1)) γ := interp_dshift σ A _ γ _
    refine ⟨hAd.symm ▸ hA, fun σ' ρ' γ' href => ?_⟩
    have hρ'eq : extI (fun n => ρ' (n + 1)) (ρ' 0) = ρ' := by funext n; cases n <;> rfl
    have hst : StateRef S Γ σ (fun n => ρ (n + 1)) γ σ' (fun n => ρ' (n + 1)) γ' :=
      ⟨href.1, href.2.1, ⟨hρtail, fun n => href.2.2.1.2.1 (n + 1), fun n => href.2.2.1.2.2 (n + 1)⟩,
        (envEq_dshift Γ γ γ').1 href.2.2.2⟩
    have hAd' : interp σ' A.dshift ρ' γ' = interp σ' A (fun n => ρ' (n + 1)) γ' := by
      calc interp σ' A.dshift ρ' γ'
          = interp σ' A.dshift (extI (fun n => ρ' (n + 1)) (ρ' 0)) γ' := by rw [hρ'eq]
        _ = interp σ' A (fun n => ρ' (n + 1)) γ' := interp_dshift σ' A _ γ' _
    rw [hAd, hAd']
    exact hAinv σ' _ γ' hst

theorem semWf_env_stateRef {S : Sig} {Φ : I} {Γ : Ctx} (h : SemWf S Φ Γ)
    {σ σ' : SigEnv} {ρ ρ' : Nat → I.M4} {γ γ' : Nat → V}
    (hΦ : Φ.eval ρ = .one) (hγ : EnvOK σ ρ Γ γ) (href : StateRef S Γ σ ρ γ σ' ρ' γ') :
    EnvOK σ' ρ' Γ γ' := by
  induction Γ generalizing γ γ' with
  | nil => trivial
  | cons A Γ ih =>
    have htail : StateRef S Γ σ ρ (fun n => γ (n + 1)) σ' ρ' (fun n => γ' (n + 1)) :=
      ⟨href.1, href.2.1, href.2.2.1, href.2.2.2.2⟩
    refine ⟨ih h.1 hγ.1 htail, ?_⟩
    have hAinv := (h.2 σ ρ (fun n => γ (n + 1)) href.1 href.2.2.1.1 hΦ hγ.1).2
      σ' ρ' (fun n => γ' (n + 1)) htail
    rw [← hAinv, ← href.2.2.2.1]
    exact hγ.2

theorem semWf_lookup {S : Sig} {Φ : I} {Γ : Ctx} (h : SemWf S Φ Γ)
    {σ : SigEnv} {ρ : Nat → I.M4} {γ : Nat → V}
    (hσ : SigExtends (interpSig S) σ S.length) (hρ : K3Asg ρ) (hΦ : Φ.eval ρ = .one)
    (hγ : EnvOK σ ρ Γ γ) {x : Nat} {A : Tm} (hl : Γ.lookup x = some A) :
    TyCode (interp σ A ρ γ) ∧ γ x ∈ El (interp σ A ρ γ) ∧
      ∀ σ' ρ' γ', StateRef S Γ σ ρ γ σ' ρ' γ' →
        γ x = γ' x ∧ interp σ A ρ γ = interp σ' A ρ' γ' := by
  induction Γ generalizing x A γ with
  | nil => cases hl
  | cons B Γ ih =>
    cases x with
    | zero =>
      simp only [Ctx.lookup, Option.some.injEq] at hl
      subst hl
      obtain ⟨hB, hBinv⟩ := h.2 σ ρ (fun n => γ (n + 1)) hσ hρ hΦ hγ.1
      have hsh : ∀ σ' ρ' γ', interp σ' B.shift ρ' γ' = interp σ' B ρ' (fun n => γ' (n + 1)) :=
        fun σ' ρ' γ' => interp_ren σ' B Nat.succ id ρ' γ'
      rw [hsh σ ρ γ]
      refine ⟨hB, hγ.2, fun σ' ρ' γ' href => ?_⟩
      rw [hsh σ' ρ' γ']
      exact ⟨href.2.2.2.1,
        hBinv σ' ρ' (fun n => γ' (n + 1)) ⟨href.1, href.2.1, href.2.2.1, href.2.2.2.2⟩⟩
    | succ x =>
      simp only [Ctx.lookup, Option.map_eq_some_iff] at hl
      obtain ⟨A', hA', rfl⟩ := hl
      obtain ⟨hTy, hMem, hInv⟩ := ih h.1 hγ.1 hA'
      have hsh : ∀ σ' ρ' γ', interp σ' A'.shift ρ' γ' = interp σ' A' ρ' (fun n => γ' (n + 1)) :=
        fun σ' ρ' γ' => interp_ren σ' A' Nat.succ id ρ' γ'
      rw [hsh σ ρ γ]
      refine ⟨hTy, hMem, fun σ' ρ' γ' href => ?_⟩
      rw [hsh σ' ρ' γ']
      exact hInv σ' ρ' (fun n => γ' (n + 1)) ⟨href.1, href.2.1, href.2.2.1, href.2.2.2.2⟩

theorem semEq_of_eq_left {S : Sig} {Φ : I} {Γ : Ctx} {lhs rhs T : Tm} (hlhs : SemTy S Φ Γ lhs T)
    (heq : ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → Φ.eval ρ = .one →
      EnvOK σ ρ Γ γ → interp σ lhs ρ γ = interp σ rhs ρ γ) :
    SemEq S Φ Γ lhs rhs T := by
  refine ⟨hlhs.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
  obtain ⟨hT, hmem, hinv⟩ := hlhs.2 σ ρ γ hσ hρ hΦ hγ
  have hl := heq σ ρ γ hσ hρ hΦ hγ
  refine ⟨hT, hmem, hl ▸ hmem, hl, fun σ' ρ' γ' href => ?_⟩
  obtain ⟨hli, hTi⟩ := hinv σ' ρ' γ' href
  have hΦ' := href.2.2.1.eval_one hΦ
  have hγ' := semWf_env_stateRef hlhs.1 hΦ hγ href
  have hr := heq σ' ρ' γ' href.2.1 href.2.2.1.2.1 hΦ' hγ'
  exact ⟨hli, hl.symm.trans (hli.trans hr), hTi⟩

/-! ## Non-emptiness and defensive-check inversion helpers -/

theorem TyCode_mem_ne_empty {c v : V} (hc : TyCode c) (hv : v ∈ El c) : v ≠ ZF.empty := by
  rw [TyCode, WF_eq_WFLayer] at hc
  induction hc generalizing v with
  | empty => rw [El_emptyC] at hv; exact absurd hv (ZF.not_mem_empty v)
  | nat => obtain ⟨_, rfl⟩ := mem_El_natC.1 hv; exact ZF.pair_ne_empty _ _
  | le => obtain ⟨rfl, _⟩ := mem_El_leC.1 hv; exact ZF.pair_ne_empty _ _
  | bool => rcases mem_El_boolC.1 hv with rfl | rfl <;> exact ZF.pair_ne_empty _ _
  | u32 => obtain ⟨_, rfl⟩ := mem_El_u32C.1 hv; exact ZF.pair_ne_empty _ _
  | univ hu =>
    dsimp only [UnivBelow] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    exact TyCode_ne_empty (TyCode_of_WF (by omega) (WF_of_mem_univC hv))
  | pi _ _ _ _ => obtain ⟨_, _, rfl⟩ := mem_El_piC.1 hv; exact ZF.pair_ne_empty _ _
  | sigma _ _ _ _ => obtain ⟨_, _, _, _, rfl⟩ := mem_El_sigmaC.1 hv; exact ZF.pair_ne_empty _ _
  | path _ _ _ ihA => exact ihA (mem_El_pathC.1 hv).1
  | ipi _ ihA => rw [El_ipiC] at hv; exact ihA hv
  | idTy _ _ _ _ => obtain ⟨rfl, _⟩ := mem_El_idC.1 hv; exact ZF.pair_ne_empty _ _
  | data _ _ hne =>
    rw [El_dataC] at hv
    intro heq
    exact hne (heq ▸ hv)

theorem appVal_lamVal_not_mem {D : V} {f : V → V} {x : V} (hx : x ∉ D) :
    appVal (lamVal D f) x = ZF.empty := by
  have h : ∃ gr, lamVal D f = ZF.pair tagLam gr := ⟨ZF.graph D f, rfl⟩
  unfold appVal
  rw [dif_pos h]
  have hgr : Classical.choose h = ZF.graph D f := (ZF.pair_inj (Classical.choose_spec h)).2.symm
  rw [hgr, ZF.lookup_graph_not_mem hx]

theorem appVal_empty (x : V) : appVal ZF.empty x = ZF.empty := by
  unfold appVal
  rw [dif_neg]
  rintro ⟨gr, h⟩
  exact ZF.pair_ne_empty tagLam gr h.symm

theorem interp_univ_inv {σ : SigEnv} {l : Nat} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : TyCode (interp σ (.univ l) ρ γ)) :
    l ≤ maxLevel ∧ interp σ (.univ l) ρ γ = univC l := by
  unfold interp at h ⊢
  split at h
  · next hl => exact ⟨hl, if_pos hl⟩
  · exact absurd rfl (TyCode_ne_empty h)

theorem interp_pi_inv {σ : SigEnv} {A B : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp σ (.pi A B) ρ γ ≠ ZF.empty) :
    TyCode (interp σ A ρ γ) ∧
    interp σ (.pi A B) ρ γ = piC (interp σ A ρ γ) (fun x => interp σ B ρ (extE γ x)) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hA => exact ⟨hA, if_pos hA⟩
  · exact absurd rfl h

theorem interp_sigma_inv {σ : SigEnv} {A B : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp σ (.sigma A B) ρ γ ≠ ZF.empty) :
    TyCode (interp σ A ρ γ) ∧
    interp σ (.sigma A B) ρ γ = sigmaC (interp σ A ρ γ) (fun x => interp σ B ρ (extE γ x)) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hA => exact ⟨hA, if_pos hA⟩
  · exact absurd rfl h

theorem interp_path_inv {σ : SigEnv} {A a b : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp σ (.path A a b) ρ γ ≠ ZF.empty) :
    interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ ∧
    interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ ∧
    TyCode (interp σ A (extI ρ .a) γ) ∧
    interp σ (.path A a b) ρ γ = pathC (interp σ A (extI ρ .a) γ) (interp σ a ρ γ) (interp σ b ρ γ) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2.1, hc.2.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_ipi_inv {σ : SigEnv} {A : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp σ (.ipi A) ρ γ ≠ ZF.empty) :
    interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ ∧
    interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ ∧
    TyCode (interp σ A (extI ρ .a) γ) ∧
    interp σ (.ipi A) ρ γ = ipiC (interp σ A (extI ρ .a) γ) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2.1, hc.2.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_idTy_inv {σ : SigEnv} {A a b : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp σ (.idTy A a b) ρ γ ≠ ZF.empty) :
    TyCode (interp σ A ρ γ) ∧
    interp σ (.idTy A a b) ρ γ = idC (interp σ A ρ γ) (interp σ a ρ γ) (interp σ b ρ γ) := by
  dsimp only [interp] at h ⊢
  split at h
  · next hA => exact ⟨hA, if_pos hA⟩
  · exact absurd rfl h

theorem interp_plam_inv {σ : SigEnv} {t : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp σ (.plam t) ρ γ ≠ ZF.empty) :
    interp σ t (extI ρ .zero) γ = interp σ t (extI ρ .a) γ ∧
    interp σ t (extI ρ .one) γ = interp σ t (extI ρ .a) γ ∧
    interp σ (.plam t) ρ γ = interp σ t (extI ρ .a) γ := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_transp_inv {σ : SigEnv} {A : Tm} {φ : I} {a : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp σ (.transp A φ a) ρ γ ≠ ZF.empty) :
    interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ ∧
    interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ ∧
    TyCode (interp σ A (extI ρ .a) γ) ∧
    interp σ a ρ γ ∈ El (interp σ A (extI ρ .a) γ) ∧
    interp σ (.transp A φ a) ρ γ = interp σ a ρ γ := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_hcomp_inv {σ : SigEnv} {A : Tm} {φ : I} {u a : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h : interp σ (.hcomp A φ u a) ρ γ ≠ ZF.empty) :
    TyCode (interp σ A ρ γ) ∧
    interp σ a ρ γ ∈ El (interp σ A ρ γ) ∧
    (φ.eval ρ = .one →
      interp σ u (extI ρ .zero) γ = interp σ a ρ γ ∧
      interp σ u (extI ρ .a) γ = interp σ a ρ γ ∧
      interp σ u (extI ρ .one) γ = interp σ a ρ γ) ∧
    interp σ (.hcomp A φ u a) ρ γ = interp σ a ρ γ := by
  dsimp only [interp] at h ⊢
  split at h
  · next hc => exact ⟨hc.1, hc.2.1, hc.2.2, if_pos hc⟩
  · exact absurd rfl h

theorem interp_plam_of {σ : SigEnv} {t : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h0 : interp σ t (extI ρ .zero) γ = interp σ t (extI ρ .a) γ)
    (h1 : interp σ t (extI ρ .one) γ = interp σ t (extI ρ .a) γ) :
    interp σ (.plam t) ρ γ = interp σ t (extI ρ .a) γ := by
  dsimp only [interp]; exact if_pos ⟨h0, h1⟩

theorem interp_transp_of {σ : SigEnv} {A : Tm} {φ : I} {a : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (h0 : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ)
    (h1 : interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ)
    (hTy : TyCode (interp σ A (extI ρ .a) γ))
    (ha : interp σ a ρ γ ∈ El (interp σ A (extI ρ .a) γ)) :
    interp σ (.transp A φ a) ρ γ = interp σ a ρ γ := by
  dsimp only [interp]; exact if_pos ⟨h0, h1, hTy, ha⟩

theorem interp_hcomp_of {σ : SigEnv} {A : Tm} {φ : I} {u a : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (hTy : TyCode (interp σ A ρ γ))
    (ha : interp σ a ρ γ ∈ El (interp σ A ρ γ))
    (hu : φ.eval ρ = .one →
      interp σ u (extI ρ .zero) γ = interp σ a ρ γ ∧
      interp σ u (extI ρ .a) γ = interp σ a ρ γ ∧
      interp σ u (extI ρ .one) γ = interp σ a ρ γ) :
    interp σ (.hcomp A φ u a) ρ γ = interp σ a ρ γ := by
  dsimp only [interp]; exact if_pos ⟨hTy, ha, hu⟩

theorem interp_split_of {σ : SigEnv} {φ ψ : I} {t u : Tm} {ρ : Nat → I.M4} {γ : Nat → V} {v : V}
    (hor : φ.eval ρ = .one ∨ ψ.eval ρ = .one)
    (ht : φ.eval ρ = .one → interp σ t ρ γ = v)
    (hu : ψ.eval ρ = .one → interp σ u ρ γ = v) :
    interp σ (.split φ t ψ u) ρ γ = v := by
  dsimp only [interp]
  by_cases hφ : φ.eval ρ = .one
  · by_cases hψ : ψ.eval ρ = .one
    · rw [if_pos ⟨hφ, hψ⟩, ht hφ, hu hψ, if_pos rfl]
    · rw [if_neg (fun h => hψ h.2), if_pos hφ, ht hφ]
  · have hψ : ψ.eval ρ = .one := hor.resolve_left hφ
    rw [if_neg (fun h => hφ h.1), if_neg hφ, if_pos hψ, hu hψ]

theorem interp_dsubst (σ : SigEnv) (t : Tm) (τ : Nat → I) (ρ : Nat → I.M4) (γ : Nat → V) :
    interp σ (t.dsubst τ) ρ γ = interp σ t (fun i => (τ i).eval ρ) γ := by
  rw [Tm.dsubst, interp_subst]; rfl

theorem eval_bind2 (r : I) (ρ : Nat → I.M4) (v w : I.M4) :
    (fun i => (Tm.bind2 r i).eval (extI (extI ρ v) w)) = extI ρ (r.eval (extI (extI ρ v) w)) := by
  funext i; cases i <;> rfl

theorem const_line_at {σ : SigEnv} {A : Tm} {ρ : Nat → I.M4} {γ : Nat → V} {w : I.M4}
    (hw : isK3 w)
    (h0 : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ)
    (h1 : interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ) :
    interp σ A (extI ρ w) γ = interp σ A (extI ρ .a) γ := by
  unfold isK3 at hw
  cases w with
  | zero => exact h0
  | a => rfl
  | one => exact h1
  | b => exact absurd rfl hw

theorem const_line_dinst {σ : SigEnv} {A : Tm} {r : I} {ρ : Nat → I.M4} {γ : Nat → V}
    (hρ : K3Asg ρ)
    (h0 : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ)
    (h1 : interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ) :
    interp σ (A.dinst r) ρ γ = interp σ A (extI ρ .a) γ := by
  rw [interp_dinst]
  exact const_line_at (eval_k3 hρ r) h0 h1

theorem eval_cof_one {ρ : Nat → I.M4} {Φ φ : I} :
    (cof Φ φ).eval ρ = .one ↔ Φ.eval ρ = .one ∧ φ.eval ρ = .one := by
  cases Φ with
  | one => simp [cof, I.eval]
  | zero | var _ | neg _ | and _ _ | or _ _ => simp [cof, I.eval, meet_one_iff]

/-! ## No-confusion of type formers -/

theorem headTag_eq_of_eq {σ : SigEnv} {X Y : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (hX : TyCode (interp σ X ρ γ)) (hEq : interp σ X ρ γ = interp σ Y ρ γ)
    {tx ty : Nat} (hx : X.headTag = some tx) (hy : Y.headTag = some ty) : tx = ty := by
  have hXne : interp σ X ρ γ ≠ ZF.empty := TyCode_ne_empty hX
  have hYne : interp σ Y ρ γ ≠ ZF.empty := hEq ▸ hXne
  have tagOf : ∀ {Z : Tm} {t : Nat}, interp σ Z ρ γ ≠ ZF.empty → Z.headTag = some t →
      (t < 10 ∧ interp σ Z ρ γ = univC t) ∨
      (t = 10 ∧ codeTag (interp σ Z ρ γ) = tagPi) ∨
      (t = 11 ∧ codeTag (interp σ Z ρ γ) = tagSigma) ∨
      (t = 12 ∧ codeTag (interp σ Z ρ γ) = tagPath) ∨
      (t = 13 ∧ codeTag (interp σ Z ρ γ) = tagIPi) ∨
      (t = 14 ∧ codeTag (interp σ Z ρ γ) = tagNatTy) ∨
      (t = 15 ∧ codeTag (interp σ Z ρ γ) = tagLeTy) ∨
      (t = 16 ∧ codeTag (interp σ Z ρ γ) = tagBoolTy) ∨
      (t = 17 ∧ codeTag (interp σ Z ρ γ) = tagU32Ty) ∨
      (t = 18 ∧ codeTag (interp σ Z ρ γ) = tagIdTy) ∨
      (∃ d, t = 20 + d ∧ codeTag (interp σ Z ρ γ) = tagDataTy ∧
        ZF.fst (ZF.snd (ZF.fst (interp σ Z ρ γ))) = ZF.natV d) := by
    intro Z t hZne hZt
    cases Z with
    | univ l =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      dsimp only [interp] at hZne ⊢
      split at hZne
      · next hl => exact Or.inl ⟨by have : maxLevel = 4 := rfl; omega, if_pos hl⟩
      · exact absurd rfl hZne
    | pi _ _ =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      obtain ⟨_, he⟩ := interp_pi_inv hZne
      exact Or.inr (Or.inl ⟨rfl, by rw [he, codeTag_piC]⟩)
    | sigma _ _ =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      obtain ⟨_, he⟩ := interp_sigma_inv hZne
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [he, codeTag_sigmaC]⟩))
    | path _ _ _ =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      obtain ⟨_, _, _, he⟩ := interp_path_inv hZne
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [he, codeTag_pathC]⟩)))
    | ipi _ =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      obtain ⟨_, _, _, he⟩ := interp_ipi_inv hZne
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [he, codeTag_ipiC]⟩))))
    | nat =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, codeTag_natC⟩)))))
    | le _ _ =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, codeTag_leC _ _⟩))))))
    | bool =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, codeTag_boolC⟩)))))))
    | u32 =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, codeTag_u32C⟩))))))))
    | idTy _ _ _ =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      obtain ⟨_, he⟩ := interp_idTy_inv hZne
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [he, codeTag_idC]⟩)))))))))
    | data d ps =>
      simp only [Tm.headTag, Option.some.injEq] at hZt; subst hZt
      dsimp only [interp] at hZne ⊢
      cases hσ : σ d with
      | none => rw [hσ] at hZne; exact absurd rfl hZne
      | some dec =>
        cases dec with
        | defVal _ => rw [hσ] at hZne; exact absurd rfl hZne
        | dataVal ds =>
          dsimp only
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, rfl, ?_, ?_⟩)))))))))
          · exact codeTag_dataC _ _ _
          · simp [dataC, ZF.fst_pair, ZF.snd_pair]
    | _ => simp [Tm.headTag] at hZt
  have h1 := tagOf hXne hx
  have h2 := tagOf hYne hy
  have hct : codeTag (interp σ X ρ γ) = codeTag (interp σ Y ρ γ) := congrArg codeTag hEq
  rcases h1 with ⟨_, hu1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ | ⟨d1, rfl, hc1, hd1⟩ <;>
  rcases h2 with ⟨_, hu2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ | ⟨d2, rfl, hc2, hd2⟩
  all_goals first
    | rfl
    | (have := hu1.symm.trans (hEq.trans hu2)
       exact ZF.natV_inj (ZF.pair_inj (ZF.pair_inj this).1).2)
    | (have : ZF.natV d1 = ZF.natV d2 := by rw [← hd1, hEq, hd2]
       rw [ZF.natV_inj this])
    | (try rw [hu1, codeTag_univC] at hct
       try rw [hu2, codeTag_univC] at hct
       try rw [hc1] at hct
       try rw [hc2] at hct
       simp only [tagUniv, tagPi, tagSigma, tagPath, tagIPi, tagNatTy, tagLeTy, tagBoolTy,
         tagU32Ty, tagIdTy, tagDataTy] at hct
       exact absurd (ZF.natV_inj hct) (by decide))

theorem headClash_absurd {σ : SigEnv} {X Y : Tm} {ρ : Nat → I.M4} {γ : Nat → V}
    (hcl : X.headClash Y = true) (hX : TyCode (interp σ X ρ γ))
    (hEq : interp σ X ρ γ = interp σ Y ρ γ) : False := by
  unfold Tm.headClash at hcl
  cases hx : X.headTag with
  | none => simp [hx] at hcl
  | some tx =>
    cases hy : Y.headTag with
    | none => simp [hx, hy] at hcl
    | some ty =>
      simp only [hx, hy, bne_iff_ne, ne_eq] at hcl
      exact hcl (headTag_eq_of_eq hX hEq hx hy)

/-! ## Derived CHM Kan lemmas -/

theorem interp_transpFill_const {σ : SigEnv} {A : Tm} {φ : I} {a : Tm} {ρ : Nat → I.M4}
    {γ : Nat → V} {C : V}
    (hA : ∀ w, isK3 w → interp σ A (extI ρ w) γ = C) (hC : TyCode C) (ha : interp σ a ρ γ ∈ El C)
    {v : I.M4} (hv : isK3 v) :
    interp σ (Tm.transpFill A φ a) (extI ρ v) γ = interp σ a ρ γ := by
  unfold Tm.transpFill
  have hAt : ∀ w, isK3 w →
      interp σ (A.dsubst (Tm.bind2 (.and (.var 1) (.var 0)))) (extI (extI ρ v) w) γ = C := by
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

theorem interp_hfill_const {σ : SigEnv} {A : Tm} {φ : I} {u u0 : Tm} {ρ : Nat → I.M4}
    {γ : Nat → V}
    (hρ : K3Asg ρ) (hA : TyCode (interp σ A ρ γ)) (hu0 : interp σ u0 ρ γ ∈ El (interp σ A ρ γ))
    (hu : φ.eval ρ = .one → ∀ w, isK3 w → interp σ u (extI ρ w) γ = interp σ u0 ρ γ)
    {v : I.M4} (hv : isK3 v) :
    interp σ (Tm.hfill A φ u u0) (extI ρ v) γ = interp σ u0 ρ γ := by
  unfold Tm.hfill
  have hk : ∀ w, isK3 w → isK3 (v.meet w) := fun w hw => by
    unfold isK3 at hv hw ⊢; cases v <;> cases w <;> simp_all <;> decide
  have hbranch : (I.or φ.shift (.neg (.var 0))).eval (extI ρ v) = .one → ∀ w, isK3 w →
      interp σ (.split φ.shift.shift (u.dsubst (Tm.bind2 (.and (.var 1) (.var 0))))
        (.neg (.var 1)) u0.dshift.dshift) (extI (extI ρ v) w) γ = interp σ u0 ρ γ := by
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

theorem interp_comp_const {σ : SigEnv} {C : Tm} {ψ : I} {u u0 : Tm} {ρ : Nat → I.M4}
    {γ : Nat → V} {D : V}
    (hC : ∀ w, isK3 w → interp σ C (extI ρ w) γ = D) (hD : TyCode D) (hu0 : interp σ u0 ρ γ ∈ El D)
    (hu : ψ.eval ρ = .one → ∀ w, isK3 w → interp σ u (extI ρ w) γ = interp σ u0 ρ γ) :
    interp σ (Tm.comp C ψ u u0) ρ γ = interp σ u0 ρ γ := by
  unfold Tm.comp
  have hC1 : interp σ (C.dinst .one) ρ γ = D := by rw [interp_dinst]; exact hC .one (by decide)
  have hbase : interp σ (.transp C .zero u0) ρ γ = interp σ u0 ρ γ :=
    interp_transp_of
      ((hC .zero (by decide)).trans (hC .a (by decide)).symm)
      ((hC .one (by decide)).trans (hC .a (by decide)).symm)
      ((hC .a (by decide)).symm ▸ hD)
      ((hC .a (by decide)).symm ▸ hu0)
  have htube : ψ.eval ρ = .one → ∀ w, isK3 w →
      interp σ (.transp (C.dsubst (Tm.bind2 (.or (.var 1) (.var 0)))) (.var 0) u) (extI ρ w) γ =
      interp σ u0 ρ γ := by
    intro hψ w hw
    have hCm : ∀ m, isK3 m →
        interp σ (C.dsubst (Tm.bind2 (.or (.var 1) (.var 0)))) (extI (extI ρ w) m) γ = D := by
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

/-! ## Standalone proofs of the 8 CHM Kan computation rules -/

theorem sound_transpPi {S : Sig} {Φ : I} {Γ : Ctx} {A B : Tm} {φ : I} {u0 T : Tm}
    (ih : SemTy S Φ Γ (.transp (.pi A B) φ u0) T) :
    SemEq S Φ Γ (.transp (.pi A B) φ u0) (Tm.transpPi A B φ u0) T := by
  refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨h0, h1, hpiTy, hu0m, htrEq⟩ := interp_transp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hATya, hpiEqa⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
  obtain ⟨_, hpiEq0⟩ := interp_pi_inv (h0.symm ▸ TyCode_ne_empty hpiTy)
  obtain ⟨_, hpiEq1⟩ := interp_pi_inv (h1.symm ▸ TyCode_ne_empty hpiTy)
  obtain ⟨hA0, hB0⟩ := piC_inj (hpiEq0.symm.trans (h0.trans hpiEqa))
  obtain ⟨hA1, hB1⟩ := piC_inj (hpiEq1.symm.trans (h1.trans hpiEqa))
  have hAconst : ∀ w, isK3 w → interp σ A (extI ρ w) γ = interp σ A (extI ρ .a) γ :=
    fun w hw => const_line_at hw hA0 hA1
  have hBconst : ∀ x ∈ El (interp σ A (extI ρ .a) γ), ∀ w, isK3 w →
      interp σ B (extI ρ w) (extE γ x) = interp σ B (extI ρ .a) (extE γ x) := fun x hx w hw =>
    const_line_at hw (hB0 x (hA0.symm ▸ hx)) (hB1 x (hA1.symm ▸ hx))
  have hBWF := (WF_pi_inv (hpiEqa ▸ hpiTy)).2
  rw [hpiEqa, mem_El_piC] at hu0m
  obtain ⟨fv, hfv, hu0eq⟩ := hu0m
  rw [htrEq]
  unfold Tm.transpPi
  have hAd1 : interp σ (A.dinst .one) ρ γ = interp σ A (extI ρ .a) γ := by
    rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
  let wTm := Tm.transp (A.shift.dsubst (Tm.bind2 (.or (.var 1) (.neg (.var 0))))) (.or φ.shift (.var 0)) (.var 0)
  let w0Tm := Tm.transp (A.shift.dsubst fun | 0 => .neg (.var 0) | n + 1 => .var (n + 1)) φ (.var 0)
  have hlam : interp σ (.lam (A.dinst .one)
      (.transp (B.subst (fun | 0 => wTm | n + 1 => Tm.var (n + 1)) I.var) φ (.app u0.shift w0Tm))) ρ γ =
      lamVal (El (interp σ A (extI ρ .a) γ)) fun x =>
        interp σ (.transp (B.subst (fun | 0 => wTm | n + 1 => Tm.var (n + 1)) I.var) φ (.app u0.shift w0Tm))
          ρ (extE γ x) := by
    change (if TyCode (interp σ (A.dinst .one) ρ γ) then _ else ZF.empty) = _
    rw [hAd1, if_pos hATya]
  change interp σ u0 ρ γ = interp σ (.lam (A.dinst .one)
      (.transp (B.subst (fun | 0 => wTm | n + 1 => Tm.var (n + 1)) I.var) φ (.app u0.shift w0Tm))) ρ γ
  rw [hlam, hu0eq]
  apply lamVal_congr
  intro x hx
  have hw0 : interp σ w0Tm ρ (extE γ x) = x := by
    have hAt : ∀ v, isK3 v →
        interp σ (A.shift.dsubst fun | 0 => .neg (.var 0) | n + 1 => .var (n + 1)) (extI ρ v) (extE γ x) =
        interp σ A (extI ρ .a) γ := by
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
  have hw : ∀ u, isK3 u → interp σ wTm (extI ρ u) (extE γ x) = x := by
    intro u hu
    have hAt : ∀ m, isK3 m →
        interp σ (A.shift.dsubst (Tm.bind2 (.or (.var 1) (.neg (.var 0))))) (extI (extI ρ u) m) (extE γ x) =
        interp σ A (extI ρ .a) γ := by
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
      interp σ (B.subst (fun | 0 => wTm | n + 1 => Tm.var (n + 1)) I.var) (extI ρ u) (extE γ x) =
      interp σ B (extI ρ .a) (extE γ x) := by
    intro u hu
    rw [interp_subst]
    have hE : (fun n => interp σ (match n with | 0 => wTm | n + 1 => Tm.var (n + 1)) (extI ρ u) (extE γ x)) =
        extE γ x := by
      funext n; cases n with
      | zero => exact hw u hu
      | succ _ => rfl
    have hI : (fun i => (I.var i).eval (extI ρ u)) = extI ρ u := rfl
    rw [hI, hE, hBconst x hx u hu]
  have happ : interp σ (.app u0.shift w0Tm) ρ (extE γ x) = fv x := by
    change appVal (interp σ u0.shift ρ (extE γ x)) (interp σ w0Tm ρ (extE γ x)) = fv x
    rw [interp_shift, hw0, hu0eq, appVal_lamVal hx]
  exact ((interp_transp_of
    ((hBsub .zero (by decide)).trans (hBsub .a (by decide)).symm)
    ((hBsub .one (by decide)).trans (hBsub .a (by decide)).symm)
    ((hBsub .a (by decide)).symm ▸ hBWF x hx)
    (by rw [hBsub .a (by decide), happ]; exact hfv x hx)).trans happ).symm

theorem sound_transpSigma {S : Sig} {Φ : I} {Γ : Ctx} {A B : Tm} {φ : I} {u0 T : Tm}
    (ih : SemTy S Φ Γ (.transp (.sigma A B) φ u0) T) :
    SemEq S Φ Γ (.transp (.sigma A B) φ u0) (Tm.transpSigma A B φ u0) T := by
  refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨h0, h1, hsgTy, hu0m, htrEq⟩ := interp_transp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hATya, hsgEqa⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
  obtain ⟨_, hsgEq0⟩ := interp_sigma_inv (h0.symm ▸ TyCode_ne_empty hsgTy)
  obtain ⟨_, hsgEq1⟩ := interp_sigma_inv (h1.symm ▸ TyCode_ne_empty hsgTy)
  obtain ⟨hA0, hB0⟩ := sigmaC_inj (hsgEq0.symm.trans (h0.trans hsgEqa))
  obtain ⟨hA1, hB1⟩ := sigmaC_inj (hsgEq1.symm.trans (h1.trans hsgEqa))
  have hAconst : ∀ w, isK3 w → interp σ A (extI ρ w) γ = interp σ A (extI ρ .a) γ :=
    fun w hw => const_line_at hw hA0 hA1
  have hBWF := (WF_sigma_inv (hsgEqa ▸ hsgTy)).2
  rw [hsgEqa, mem_El_sigmaC] at hu0m
  obtain ⟨x, hx, y, hy, hu0eq⟩ := hu0m
  have hfst : interp σ (.fst u0) ρ γ = x := by simp only [interp, hu0eq, fstVal_pairVal]
  have hsnd : interp σ (.snd u0) ρ γ = y := by simp only [interp, hu0eq, sndVal_pairVal]
  have hBconst : ∀ w, isK3 w → interp σ B (extI ρ w) (extE γ x) = interp σ B (extI ρ .a) (extE γ x) :=
    fun w hw => const_line_at hw (hB0 x (hA0.symm ▸ hx)) (hB1 x (hA1.symm ▸ hx))
  have htr1 : interp σ (.transp A φ (.fst u0)) ρ γ = x := by
    rw [interp_transp_of hA0 hA1 hATya (hfst.symm ▸ hx), hfst]
  have hfill : ∀ w, isK3 w → interp σ (Tm.transpFill A φ (.fst u0)) (extI ρ w) γ = x := fun w hw => by
    rw [interp_transpFill_const hAconst hATya (hfst.symm ▸ hx) hw, hfst]
  have hBsub : ∀ w, isK3 w →
      interp σ (B.subst (fun | 0 => Tm.transpFill A φ (.fst u0) | n + 1 => .var n) I.var) (extI ρ w) γ =
      interp σ B (extI ρ .a) (extE γ x) := fun w hw => by
    rw [interp_subst]
    have hE : (fun n => interp σ (match n with
        | 0 => Tm.transpFill A φ (.fst u0) | n + 1 => Tm.var n) (extI ρ w) γ) = extE γ x := by
      funext n; cases n with
      | zero => exact hfill w hw
      | succ _ => rfl
    have hI : (fun i => (I.var i).eval (extI ρ w)) = extI ρ w := rfl
    rw [hI, hE, hBconst w hw]
  have htr2 : interp σ (.transp (B.subst (fun | 0 => Tm.transpFill A φ (.fst u0) | n + 1 => .var n) I.var) φ (.snd u0)) ρ γ = y := by
    rw [interp_transp_of
      ((hBsub .zero (by decide)).trans (hBsub .a (by decide)).symm)
      ((hBsub .one (by decide)).trans (hBsub .a (by decide)).symm)
      ((hBsub .a (by decide)).symm ▸ hBWF x hx)
      (by rw [hBsub .a (by decide), hsnd]; exact hy), hsnd]
  rw [htrEq, hu0eq]
  unfold Tm.transpSigma
  change pairVal x y = pairVal (interp σ (.transp A φ (.fst u0)) ρ γ)
    (interp σ (.transp (B.subst (fun | 0 => Tm.transpFill A φ (.fst u0) | n + 1 => .var n) I.var) φ (.snd u0)) ρ γ)
  rw [htr1, htr2]

theorem sound_transpPath {S : Sig} {Φ : I} {Γ : Ctx} {A a b : Tm} {φ : I} {p0 T : Tm}
    (ih : SemTy S Φ Γ (.transp (.path A a b) φ p0) T) :
    SemEq S Φ Γ (.transp (.path A a b) φ p0) (Tm.transpPath A a b φ p0) T := by
  refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨h0, h1, hPTy, hp0m, htrEq⟩ := interp_transp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hAa0, hAa1, hATya, hPEqa⟩ := interp_path_inv (TyCode_ne_empty hPTy)
  obtain ⟨hA00, hA01, _, hPEq0⟩ := interp_path_inv (h0.symm ▸ TyCode_ne_empty hPTy)
  obtain ⟨hA10, hA11, _, hPEq1⟩ := interp_path_inv (h1.symm ▸ TyCode_ne_empty hPTy)
  obtain ⟨hAeq0, ha0, hb0⟩ := pathC_inj (hPEq0.symm.trans (h0.trans hPEqa))
  obtain ⟨hAeq1, ha1, hb1⟩ := pathC_inj (hPEq1.symm.trans (h1.trans hPEqa))
  have hAall : ∀ u v, isK3 u → isK3 v →
      interp σ A (extI (extI ρ u) v) γ = interp σ A (extI (extI ρ .a) .a) γ := by
    intro u v hu hv
    unfold isK3 at hu; cases u with
    | zero => rw [const_line_at hv hA00 hA01, hAeq0]
    | a => exact const_line_at hv hAa0 hAa1
    | one => rw [const_line_at hv hA10 hA11, hAeq1]
    | b => exact absurd rfl hu
  have haconst : ∀ u, isK3 u → interp σ a (extI ρ u) γ = interp σ a (extI ρ .a) γ :=
    fun u hu => const_line_at hu ha0 ha1
  have hbconst : ∀ u, isK3 u → interp σ b (extI ρ u) γ = interp σ b (extI ρ .a) γ :=
    fun u hu => const_line_at hu hb0 hb1
  rw [hPEqa, mem_El_pathC] at hp0m
  obtain ⟨hp0A, hp0a, hp0b⟩ := hp0m
  rw [htrEq]
  unfold Tm.transpPath
  let CTm := A.dsubst fun | 0 => .var 1 | 1 => .var 0 | n + 2 => .var (n + 2)
  let ins1 : Nat → I := fun | 0 => .var 0 | n + 1 => .var (n + 2)
  let sysTm := Tm.split φ.shift.shift (.papp p0.dshift.dshift (.var 1)) (.or (.neg (.var 1)) (.var 1))
    (.split (.neg (.var 1)) (a.dsubst ins1) (.var 1) (b.dsubst ins1))
  have hcompV : ∀ v, isK3 v →
      interp σ (Tm.comp CTm (.or φ.shift (.or (.neg (.var 0)) (.var 0))) sysTm
        (.papp p0.dshift (.var 0))) (extI ρ v) γ = interp σ p0 ρ γ := by
    intro v hv
    have hbaseEq : interp σ (.papp p0.dshift (.var 0)) (extI ρ v) γ = interp σ p0 ρ γ := by
      simp only [interp, interp_dshift]
    have hC : ∀ u, isK3 u → interp σ CTm (extI (extI ρ v) u) γ = interp σ A (extI (extI ρ .a) .a) γ := by
      intro u hu
      rw [interp_dsubst]
      have hswap : (fun i => (match i with | 0 => I.var 1 | 1 => .var 0 | n + 2 => .var (n + 2)).eval
          (extI (extI ρ v) u)) = extI (extI ρ u) v := by
        funext i; match i with | 0 => rfl | 1 => rfl | n + 2 => rfl
      rw [hswap, hAall u v hu hv]
    have hsys : (I.or φ.shift (.or (.neg (.var 0)) (.var 0))).eval (extI ρ v) = .one →
        ∀ u, isK3 u → interp σ sysTm (extI (extI ρ v) u) γ = interp σ (.papp p0.dshift (.var 0)) (extI ρ v) γ := by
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

theorem sound_transpIPi {S : Sig} {Φ : I} {Γ : Ctx} {A : Tm} {φ : I} {u0 T : Tm}
    (ih : SemTy S Φ Γ (.transp (.ipi A) φ u0) T) :
    SemEq S Φ Γ (.transp (.ipi A) φ u0) (Tm.transpIPi A φ u0) T := by
  refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨h0, h1, hITy, hu0m, htrEq⟩ := interp_transp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hAa0, hAa1, hATya, hIEqa⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
  obtain ⟨hA00, hA01, _, hIEq0⟩ := interp_ipi_inv (h0.symm ▸ TyCode_ne_empty hITy)
  obtain ⟨hA10, hA11, _, hIEq1⟩ := interp_ipi_inv (h1.symm ▸ TyCode_ne_empty hITy)
  have hAeq0 := ipiC_inj (hIEq0.symm.trans (h0.trans hIEqa))
  have hAeq1 := ipiC_inj (hIEq1.symm.trans (h1.trans hIEqa))
  have hAall : ∀ u v, isK3 u → isK3 v →
      interp σ A (extI (extI ρ u) v) γ = interp σ A (extI (extI ρ .a) .a) γ := by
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
      interp σ (.transp CTm φ.shift (.papp u0.dshift (.var 0))) (extI ρ v) γ = interp σ u0 ρ γ := by
    intro v hv
    have hC : ∀ u, isK3 u → interp σ CTm (extI (extI ρ v) u) γ = interp σ A (extI (extI ρ .a) .a) γ := by
      intro u hu
      rw [interp_dsubst]
      have hswap : (fun i => (match i with | 0 => I.var 1 | 1 => .var 0 | n + 2 => .var (n + 2)).eval
          (extI (extI ρ v) u)) = extI (extI ρ u) v := by
        funext i; match i with | 0 => rfl | 1 => rfl | n + 2 => rfl
      rw [hswap, hAall u v hu hv]
    have hbase : interp σ (.papp u0.dshift (.var 0)) (extI ρ v) γ = interp σ u0 ρ γ := by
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

theorem sound_hcompIPi {S : Sig} {Φ : I} {Γ : Ctx} {A : Tm} {φ : I} {u u0 T : Tm}
    (ih : SemTy S Φ Γ (.hcomp (.ipi A) φ u u0) T) :
    SemEq S Φ Γ (.hcomp (.ipi A) φ u u0) (Tm.hcompIPi A φ u u0) T := by
  refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨hITy, hu0m, htube, hhcEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hA0, hA1, hATy, hIEq⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
  rw [hIEq, El_ipiC] at hu0m
  rw [hhcEq]
  unfold Tm.hcompIPi
  let ins1 : Nat → I := fun | 0 => .var 0 | n + 1 => .var (n + 2)
  have hhcV : ∀ v, isK3 v →
      interp σ (.hcomp A φ.shift (.papp (u.dsubst ins1) (.var 1))
        (.papp u0.dshift (.var 0))) (extI ρ v) γ = interp σ u0 ρ γ := by
    intro v hv
    have hAv : interp σ A (extI ρ v) γ = interp σ A (extI ρ .a) γ := const_line_at hv hA0 hA1
    have hbase : interp σ (.papp u0.dshift (.var 0)) (extI ρ v) γ = interp σ u0 ρ γ := by
      simp only [interp, interp_dshift]
    have hins1 : ∀ w, (fun i => (ins1 i).eval (extI (extI ρ v) w)) = extI ρ w := fun w => by
      funext i; cases i <;> rfl
    rw [interp_hcomp_of (hAv.symm ▸ hATy) (by rw [hAv, hbase]; exact hu0m) (fun hφs => by
      rw [eval_shift_extI] at hφs
      obtain ⟨hu0', hua', hu1'⟩ := htube hφs
      rw [hbase]
      exact ⟨by change interp σ (u.dsubst ins1) _ _ = _; rw [interp_dsubst, hins1]; exact hu0',
             by change interp σ (u.dsubst ins1) _ _ = _; rw [interp_dsubst, hins1]; exact hua',
             by change interp σ (u.dsubst ins1) _ _ = _; rw [interp_dsubst, hins1]; exact hu1'⟩),
      hbase]
  exact ((interp_plam_of
    ((hhcV .zero (by decide)).trans (hhcV .a (by decide)).symm)
    ((hhcV .one (by decide)).trans (hhcV .a (by decide)).symm)).trans
    (hhcV .a (by decide))).symm

theorem sound_hcompPi {S : Sig} {Φ : I} {Γ : Ctx} {A B : Tm} {φ : I} {u u0 T : Tm}
    (ih : SemTy S Φ Γ (.hcomp (.pi A B) φ u u0) T) :
    SemEq S Φ Γ (.hcomp (.pi A B) φ u u0) (Tm.hcompPi A B φ u u0) T := by
  refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨hpiTy, hu0m, htube, hhcEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hATy, hpiEq⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
  have hBWF := (WF_pi_inv (hpiEq ▸ hpiTy)).2
  rw [hpiEq, mem_El_piC] at hu0m
  obtain ⟨fv, hfv, hu0eq⟩ := hu0m
  rw [hhcEq]
  unfold Tm.hcompPi
  change interp σ u0 ρ γ =
    if TyCode (interp σ A ρ γ) then
      lamVal (El (interp σ A ρ γ)) fun x =>
        interp σ (.hcomp B φ (.app u.shift (.var 0)) (.app u0.shift (.var 0))) ρ (extE γ x)
    else ZF.empty
  rw [if_pos hATy, hu0eq]
  apply lamVal_congr
  intro x hx
  have hbase : interp σ (.app u0.shift (.var 0)) ρ (extE γ x) = fv x := by
    change appVal (interp σ u0.shift ρ (extE γ x)) x = fv x
    rw [interp_shift, hu0eq, appVal_lamVal hx]
  have hsub : interp σ (.hcomp B φ (.app u.shift (.var 0)) (.app u0.shift (.var 0))) ρ (extE γ x) = fv x := by
    rw [interp_hcomp_of (hBWF x hx) (hbase.symm ▸ hfv x hx) (fun hφ => by
      obtain ⟨hu0', hua', hu1'⟩ := htube hφ
      rw [hbase]
      have hstep : ∀ w, interp σ u (extI ρ w) γ = interp σ u0 ρ γ →
          interp σ (.app u.shift (.var 0)) (extI ρ w) (extE γ x) = fv x := fun w hw => by
        change appVal (interp σ u.shift (extI ρ w) (extE γ x)) x = fv x
        rw [interp_shift, hw, hu0eq, appVal_lamVal hx]
      exact ⟨hstep .zero hu0', hstep .a hua', hstep .one hu1'⟩), hbase]
  exact hsub.symm

theorem sound_hcompSigma {S : Sig} {Φ : I} {Γ : Ctx} {A B : Tm} {φ : I} {u u0 T : Tm}
    (ih : SemTy S Φ Γ (.hcomp (.sigma A B) φ u u0) T) :
    SemEq S Φ Γ (.hcomp (.sigma A B) φ u u0) (Tm.hcompSigma A B φ u u0) T := by
  refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨hsgTy, hu0m, htube, hhcEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hATy, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
  have hBWF := (WF_sigma_inv (hsgEq ▸ hsgTy)).2
  rw [hsgEq, mem_El_sigmaC] at hu0m
  obtain ⟨x, hx, y, hy, hu0eq⟩ := hu0m
  have hfst : interp σ (.fst u0) ρ γ = x := by simp only [interp, hu0eq, fstVal_pairVal]
  have hsnd : interp σ (.snd u0) ρ γ = y := by simp only [interp, hu0eq, sndVal_pairVal]
  have hufst : φ.eval ρ = .one → ∀ w, isK3 w → interp σ (.fst u) (extI ρ w) γ = x := by
    intro hφ w hw
    obtain ⟨hu0', hua', hu1'⟩ := htube hφ
    have huw : interp σ u (extI ρ w) γ = interp σ u0 ρ γ := by
      unfold isK3 at hw; cases w with
      | zero => exact hu0' | a => exact hua' | one => exact hu1' | b => exact absurd rfl hw
    simp only [interp, huw, hu0eq, fstVal_pairVal]
  have husnd : φ.eval ρ = .one → ∀ w, isK3 w → interp σ (.snd u) (extI ρ w) γ = y := by
    intro hφ w hw
    obtain ⟨hu0', hua', hu1'⟩ := htube hφ
    have huw : interp σ u (extI ρ w) γ = interp σ u0 ρ γ := by
      unfold isK3 at hw; cases w with
      | zero => exact hu0' | a => exact hua' | one => exact hu1' | b => exact absurd rfl hw
    simp only [interp, huw, hu0eq, sndVal_pairVal]
  have hhc1 : interp σ (.hcomp A φ (.fst u) (.fst u0)) ρ γ = x := by
    rw [interp_hcomp_of hATy (hfst.symm ▸ hx) (fun hφ => by
      rw [hfst]
      exact ⟨hufst hφ .zero (by decide), hufst hφ .a (by decide), hufst hφ .one (by decide)⟩), hfst]
  have hfill : ∀ w, isK3 w → interp σ (Tm.hfill A φ (.fst u) (.fst u0)) (extI ρ w) γ = x := fun w hw => by
    rw [interp_hfill_const hρ hATy (hfst.symm ▸ hx) (fun hφ v hv => (hufst hφ v hv).trans hfst.symm) hw, hfst]
  have hBsub : ∀ w, isK3 w →
      interp σ (B.dshift.subst (fun | 0 => Tm.hfill A φ (.fst u) (.fst u0) | n + 1 => .var n) I.var)
        (extI ρ w) γ = interp σ B ρ (extE γ x) := fun w hw => by
    rw [interp_subst]
    have hE : (fun n => interp σ (match n with
        | 0 => Tm.hfill A φ (.fst u) (.fst u0) | n + 1 => Tm.var n) (extI ρ w) γ) = extE γ x := by
      funext n; cases n with
      | zero => exact hfill w hw
      | succ _ => rfl
    rw [hE]
    exact interp_dshift σ B ρ (extE γ x) w
  have hhc2 : interp σ (Tm.comp (B.dshift.subst (fun | 0 => Tm.hfill A φ (.fst u) (.fst u0) | n + 1 => .var n) I.var)
      φ (.snd u) (.snd u0)) ρ γ = y := by
    rw [interp_comp_const hBsub (hBWF x hx) (hsnd.symm ▸ hy)
      (fun hφ w hw => (husnd hφ w hw).trans hsnd.symm), hsnd]
  rw [hhcEq, hu0eq]
  unfold Tm.hcompSigma
  change pairVal x y = pairVal (interp σ (.hcomp A φ (.fst u) (.fst u0)) ρ γ)
    (interp σ (Tm.comp (B.dshift.subst (fun | 0 => Tm.hfill A φ (.fst u) (.fst u0) | n + 1 => .var n) I.var)
      φ (.snd u) (.snd u0)) ρ γ)
  rw [hhc1, hhc2]

theorem sound_hcompPath {S : Sig} {Φ : I} {Γ : Ctx} {A a b : Tm} {φ : I} {u p0 T : Tm}
    (ih : SemTy S Φ Γ (.hcomp (.path A a b) φ u p0) T) :
    SemEq S Φ Γ (.hcomp (.path A a b) φ u p0) (Tm.hcompPath A a b φ u p0) T := by
  refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
  obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨hPTy, hp0m, htube, hhcEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
  obtain ⟨hA0, hA1, hATy, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
  rw [hPEq, mem_El_pathC] at hp0m
  obtain ⟨hp0A, hp0a, hp0b⟩ := hp0m
  rw [hhcEq]
  unfold Tm.hcompPath
  let ins1 : Nat → I := fun | 0 => .var 0 | n + 1 => .var (n + 2)
  let sysTm := Tm.split φ.shift.shift (.papp (u.dsubst ins1) (.var 1)) (.or (.neg (.var 1)) (.var 1))
    (.split (.neg (.var 1)) a.dshift.dshift (.var 1) b.dshift.dshift)
  have hhcV : ∀ v, isK3 v →
      interp σ (.hcomp A (.or φ.shift (.or (.neg (.var 0)) (.var 0))) sysTm
        (.papp p0.dshift (.var 0))) (extI ρ v) γ = interp σ p0 ρ γ := by
    intro v hv
    have hAv : interp σ A (extI ρ v) γ = interp σ A (extI ρ .a) γ := const_line_at hv hA0 hA1
    have hbaseEq : interp σ (.papp p0.dshift (.var 0)) (extI ρ v) γ = interp σ p0 ρ γ := by
      simp only [interp, interp_dshift]
    have hsys : (I.or φ.shift (.or (.neg (.var 0)) (.var 0))).eval (extI ρ v) = .one →
        ∀ w, isK3 w → interp σ sysTm (extI (extI ρ v) w) γ = interp σ p0 ρ γ := by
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
        change interp σ (u.dsubst ins1) (extI (extI ρ v) w) γ = interp σ p0 ρ γ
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

/-! ## Telescope and inductive method-typing lemmas -/

theorem teleSet_substTele (σ : SigEnv) (ρ : Nat → I.M4) :
    ∀ (Δ : List Tm) (sub : Nat → Tm) (γ : Nat → V),
      teleSet σ ρ (substTele sub I.var Δ) γ =
        teleSet σ ρ Δ (fun n => interp σ (sub n) ρ γ)
  | [], _, _ => rfl
  | T :: Δ, sub, γ => by
    simp only [substTele, teleSet, interp_subst]
    have hρ : (fun i => (I.var i).eval ρ) = ρ := rfl
    rw [hρ]
    congr 1
    apply ZF.ext; intro z
    simp only [ZF.mem_replace]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
    · rw [teleSet_substTele σ ρ Δ (Tm.up sub) (extE γ x)]
      have hup : (fun n => interp σ (Tm.up sub n) ρ (extE γ x)) =
          extE (fun n => interp σ (sub n) ρ γ) x := by
        funext n; cases n with
        | zero => rfl
        | succ n => exact interp_shift σ (sub n) ρ γ x
      rw [hup]
    · rw [teleSet_substTele σ ρ Δ (Tm.up sub) (extE γ x)]
      have hup : (fun n => interp σ (Tm.up sub n) ρ (extE γ x)) =
          extE (fun n => interp σ (sub n) ρ γ) x := by
        funext n; cases n with
        | zero => rfl
        | succ n => exact interp_shift σ (sub n) ρ γ x
      rw [hup]

theorem teleSet_instTele (σ : SigEnv) (ρ : Nat → I.M4) (a : Tm) (Δ : List Tm) (γ : Nat → V) :
    teleSet σ ρ (instTele a Δ) γ = teleSet σ ρ Δ (extE γ (interp σ a ρ γ)) := by
  rw [instTele, teleSet_substTele]
  have h : (fun n => interp σ (Tm.inst0 a n) ρ γ) = extE γ (interp σ a ρ γ) := by
    funext n; cases n <;> rfl
  rw [h]

theorem teleSet_instParams (σ : SigEnv) (ρ : Nat → I.M4) (ps : TmList) (Δ : List Tm) (γ : Nat → V) :
    teleSet σ ρ (instParams ps Δ) γ = teleSet σ ρ Δ (extList γ (interpList σ ps ρ γ)) := by
  rw [instParams, teleSet_substTele, interp_teleSub]

theorem interp_shiftBy (σ : SigEnv) (t : Tm) (ρ : Nat → I.M4) (γ : Nat → V) (vs : List V) :
    interp σ (t.shiftBy vs.length) ρ (extList γ vs) = interp σ t ρ γ := by
  rw [Tm.shiftBy, interp_ren]
  have hγ : (fun n => extList γ vs (n + vs.length)) = γ := by
    funext n
    rw [extList_lookup]
    have hge : vs.reverse.length ≤ n + vs.length := by rw [List.length_reverse]; omega
    rw [List.getElem?_eq_none hge, Nat.add_sub_cancel]
  rw [hγ]; rfl

theorem interpList_shiftBy (σ : SigEnv) (ts : TmList) (ρ : Nat → I.M4) (γ : Nat → V) (vs : List V) :
    interpList σ (Tm.renList (· + vs.length) id ts) ρ (extList γ vs) = interpList σ ts ρ γ := by
  rw [interpList_ren]
  have hγ : (fun n => extList γ vs (n + vs.length)) = γ := by
    funext n
    rw [extList_lookup]
    have hge : vs.reverse.length ≤ n + vs.length := by rw [List.length_reverse]; omega
    rw [List.getElem?_eq_none hge, Nat.add_sub_cancel]
  rw [hγ]; rfl

theorem interpList_varListRev (σ : SigEnv) (ρ : Nat → I.M4) (γ : Nat → V)
    (args rest : List V) :
    interpList σ (varListRev rest.length args.length) ρ (extList γ (args ++ rest)) = args := by
  induction args generalizing γ with
  | nil => rfl
  | cons a args ih =>
    simp only [varListRev, interpList, interp]
    congr 1
    · rw [extList_lookup, List.cons_append, List.reverse_cons, List.reverse_append]
      have hlen : (rest.reverse ++ args.reverse).length = rest.length + args.length := by simp
      rw [List.getElem?_append_right (by omega)]
      have hsub : rest.length + args.length - (rest.reverse ++ args.reverse).length = 0 := by omega
      rw [hsub]; rfl
    · exact ih (extE γ a)

private theorem El_empty_eq : El ZF.empty = ZF.empty := by
  unfold El ZF.snd
  rw [dif_neg]
  rintro ⟨b, a, h⟩
  exact ZF.pair_ne_empty a b h.symm

theorem mem_piTele_appMany {σ : SigEnv} {ρ : Nat → I.M4} :
    ∀ {Δ : List Tm} {body : Tm} {γ : Nat → V} {f : V} {nr : List V},
      f ∈ El (interp σ (piTele Δ body) ρ γ) →
      listV nr ∈ teleSet σ ρ Δ γ →
      appMany f nr ∈ El (interp σ body ρ (extList γ nr))
  | [], body, γ, f, nr, hf, hnr => by
    have hnil := listV_inj (mem_teleSet_nil.1 hnr)
    subst hnil; exact hf
  | T :: Δ, body, γ, f, nr, hf, hnr => by
    obtain ⟨x, hx, rest, hrest, heq⟩ := mem_teleSet_cons.1 hnr
    obtain ⟨nr', _, rfl⟩ := teleSet_is_lists σ ρ Δ (extE γ x) rest hrest
    have hnr_eq : nr = x :: nr' := listV_inj heq
    subst hnr_eq
    change f ∈ El (interp σ (.pi T (piTele Δ body)) ρ γ) at hf
    have hne : interp σ (.pi T (piTele Δ body)) ρ γ ≠ ZF.empty := by
      intro h0; rw [h0, El_empty_eq] at hf; exact ZF.not_mem_empty _ hf
    obtain ⟨_, hpi⟩ := interp_pi_inv hne
    rw [hpi, mem_El_piC] at hf
    obtain ⟨fv, hfv, rfl⟩ := hf
    rw [appMany_cons, appVal_lamVal hx]
    exact mem_piTele_appMany (hfv x hx) hrest

theorem mem_piRecArgs_appMany {σ : SigEnv} {ρ : Nat → I.M4} :
    ∀ {m : Nat} {D body : Tm} {γ : Nat → V} {f : V} {rs : List V},
      f ∈ El (interp σ (piRecArgs m D body) ρ γ) →
      rs.length = m →
      (∀ r ∈ rs, r ∈ El (interp σ D ρ γ)) →
      appMany f rs ∈ El (interp σ body ρ (extList γ rs))
  | 0, _, _, _, f, rs, hf, hlen, _ => by
    cases rs with
    | nil => exact hf
    | cons _ _ => simp at hlen
  | m + 1, D, body, γ, f, rs, hf, hlen, hrs => by
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      change f ∈ El (interp σ (.pi D (piRecArgs m D.shift body)) ρ γ) at hf
      have hne : interp σ (.pi D (piRecArgs m D.shift body)) ρ γ ≠ ZF.empty := by
        intro h0; rw [h0, El_empty_eq] at hf; exact ZF.not_mem_empty _ hf
      obtain ⟨_, hpi⟩ := interp_pi_inv hne
      rw [hpi, mem_El_piC] at hf
      obtain ⟨fv, hfv, rfl⟩ := hf
      have hr : r ∈ El (interp σ D ρ γ) := hrs r (List.mem_cons_self ..)
      rw [appMany_cons, appVal_lamVal hr]
      apply mem_piRecArgs_appMany (hfv r hr) (by simpa using hlen)
      intro x hx
      rw [interp_shift]
      exact hrs x (List.mem_cons_of_mem _ hx)

theorem mem_piRecIHs_appMany {σ : SigEnv} {ρ : Nat → I.M4} {m : Nat} {Pval : V} :
    ∀ {k : Nat} {P body : Tm} {γ : Nat → V} {f : V} {rs ihPref ihTail : List V},
      f ∈ El (interp σ (piRecIHs m k P body) ρ (extList γ (rs ++ ihPref))) →
      (hrm : rs.length = m) →
      (hpk : ihPref.length + k = m) →
      (hlen : ihTail.length = k) →
      (∀ vs : List V, interp σ (P.shiftBy vs.length) ρ (extList γ (rs ++ ihPref ++ vs)) = Pval) →
      (∀ j (hj : j < k), ihTail[j]'(by omega) ∈ El (appVal Pval (rs[ihPref.length + j]'(by omega)))) →
      appMany f ihTail ∈ El (interp σ body ρ (extList γ (rs ++ ihPref ++ ihTail)))
  | 0, _, _, γ, f, rs, ihPref, ihTail, hf, _, _, hlen, _, _ => by
    cases ihTail with
    | nil => simpa [List.append_nil] using hf
    | cons _ _ => simp at hlen
  | k + 1, P, body, γ, f, rs, ihPref, ihTail, hf, hrm, hpk, hlen, hPval, hihs => by
    cases ihTail with
    | nil => simp at hlen
    | cons ih0 ihTail =>
      change f ∈ El (interp σ (.pi (.app P (.var (m - 1))) (piRecIHs m k P.shift body)) ρ
          (extList γ (rs ++ ihPref))) at hf
      have hne : interp σ (.pi (.app P (.var (m - 1))) (piRecIHs m k P.shift body)) ρ
          (extList γ (rs ++ ihPref)) ≠ ZF.empty := by
        intro h0; rw [h0, El_empty_eq] at hf; exact ZF.not_mem_empty _ hf
      obtain ⟨_, hpi⟩ := interp_pi_inv hne
      rw [hpi, mem_El_piC] at hf
      obtain ⟨fv, hfv, rfl⟩ := hf
      have hP0 : interp σ P ρ (extList γ (rs ++ ihPref)) = Pval := by
        have h0 := hPval []
        simp only [List.length_nil, List.append_nil] at h0
        have hsh0 : interp σ (P.shiftBy 0) ρ (extList γ (rs ++ ihPref)) =
            interp σ P ρ (extList γ (rs ++ ihPref)) := by
          rw [Tm.shiftBy, interp_ren]; rfl
        exact hsh0.symm.trans h0
      have hvar : extList γ (rs ++ ihPref) (m - 1) = rs[ihPref.length]'(by omega) := by
        rw [extList_lookup, List.reverse_append]
        have hihLen : ihPref.reverse.length = ihPref.length := List.length_reverse
        have hrsLen : rs.reverse.length = rs.length := List.length_reverse
        have hge : ihPref.reverse.length ≤ m - 1 := by rw [hihLen]; omega
        rw [List.getElem?_append_right hge]
        have hidx : m - 1 - ihPref.reverse.length < rs.reverse.length := by
          rw [hihLen, hrsLen]; omega
        rw [List.getElem?_eq_getElem hidx, List.getElem_reverse]
        dsimp only
        congr 1; rw [hihLen]; omega
      have hih0 : ih0 ∈ El (interp σ (.app P (.var (m - 1))) ρ (extList γ (rs ++ ihPref))) := by
        simp only [interp, hP0, hvar]
        simpa using hihs 0 (by omega)
      rw [appMany_cons, appVal_lamVal hih0]
      have hNext := hfv ih0 hih0
      have hExt : extE (extList γ (rs ++ ihPref)) ih0 = extList γ (rs ++ (ihPref ++ [ih0])) := by
        rw [← List.append_assoc, extList_snoc]
      rw [hExt] at hNext
      have hres := mem_piRecIHs_appMany (Pval := Pval) (k := k) (P := P.shift) (body := body)
        (γ := γ) (rs := rs) (ihPref := ihPref ++ [ih0]) (ihTail := ihTail) hNext hrm
        (by simp; omega) (by simpa using hlen)
        (fun vs => by
          have h1 := hPval (ih0 :: vs)
          simp only [List.length_cons] at h1
          have hsh : interp σ (P.shift.shiftBy vs.length) ρ
              (extList γ (rs ++ (ihPref ++ [ih0]) ++ vs)) =
              interp σ (P.shiftBy (vs.length + 1)) ρ (extList γ (rs ++ ihPref ++ ih0 :: vs)) := by
            rw [Tm.shiftBy, Tm.shiftBy, Tm.shift, interp_ren, interp_ren, interp_ren]
            have hlst : rs ++ (ihPref ++ [ih0]) ++ vs = rs ++ ihPref ++ ih0 :: vs := by
              rw [List.append_assoc, List.append_assoc, ← List.append_assoc rs]; rfl
            rw [hlst]
            congr 1; funext n; congr 1; omega
          exact hsh.trans h1)
        (fun j hj => by
          have h := hihs (j + 1) (by omega)
          have hidx : (ihPref ++ [ih0]).length + j = ihPref.length + (j + 1) := by simp; omega
          have heq : rs[(ihPref ++ [ih0]).length + j]'(by omega) =
              rs[ihPref.length + (j + 1)]'(by omega) := by
            congr 1
          rw [heq]; exact h)
      simpa [List.append_assoc] using hres

theorem mem_methodType_appMany {σ : SigEnv} {ρ : Nat → I.M4} {γ : Nat → V}
    {d c : Nat} {ds : DataSem} {ps : TmList} {cdecl : CtorDecl} {P : Tm} {mc : V}
    {nr rs ihs : List V}
    (hσd : σ d = some (.dataVal ds))
    (hnl : ds.nonRecLen[c]? = some cdecl.nonRec.length)
    (hmc : mc ∈ El (interp σ (methodType d c ps cdecl P) ρ γ))
    (hnr : listV nr ∈ teleSet σ ρ cdecl.nonRec (extList γ (interpList σ ps ρ γ)))
    (hrs_len : rs.length = cdecl.numRec)
    (hrs_mem : ∀ r ∈ rs, r ∈ El (interp σ (.data d ps) ρ γ))
    (hihs_len : ihs.length = cdecl.numRec)
    (hihs_mem : ∀ j (hj : j < cdecl.numRec),
      ihs[j]'(by omega) ∈ El (appVal (interp σ P ρ γ) (rs[j]'(by omega)))) :
    appMany mc (nr ++ rs ++ ihs) ∈
      El (appVal (interp σ P ρ γ) (ctorVal c nr rs)) := by
  have hnr_len : nr.length = cdecl.nonRec.length := by
    obtain ⟨nr', hlen, heq⟩ := teleSet_is_lists σ ρ cdecl.nonRec _ _ hnr
    rw [listV_inj heq]; exact hlen
  unfold methodType at hmc
  have hnr' : listV nr ∈ teleSet σ ρ (instParams ps cdecl.nonRec) γ := by
    rwa [teleSet_instParams]
  have h1 := mem_piTele_appMany hmc hnr'
  have hq : (instParams ps cdecl.nonRec).length = nr.length := by
    have : ∀ (sub : Nat → Tm) (Δ : List Tm), (substTele sub I.var Δ).length = Δ.length := by
      intro sub Δ; induction Δ generalizing sub with
      | nil => rfl
      | cons _ _ ih => simp [substTele, ih]
    rw [instParams, this, hnr_len]
  have hD : interp σ (.data d (Tm.renList (· + (instParams ps cdecl.nonRec).length) id ps)) ρ
      (extList γ nr) = interp σ (.data d ps) ρ γ := by
    simp only [interp, hq, interpList_shiftBy]
  have h2 := mem_piRecArgs_appMany h1 hrs_len (fun r hr => by rw [hD]; exact hrs_mem r hr)
  rw [← extList_append] at h2
  have h2' : appMany (appMany mc nr) rs ∈
      El (interp σ (piRecIHs cdecl.numRec cdecl.numRec
        (P.shiftBy ((instParams ps cdecl.nonRec).length + cdecl.numRec))
        (.app (P.shiftBy ((instParams ps cdecl.nonRec).length + cdecl.numRec + cdecl.numRec))
          (.ctor d c (Tm.renList (· + ((instParams ps cdecl.nonRec).length + cdecl.numRec + cdecl.numRec)) id ps)
            (varListRev cdecl.numRec ((instParams ps cdecl.nonRec).length + cdecl.numRec)))))
        ρ (extList (extList γ nr) (rs ++ []))) := by
    simpa [extList_append, List.append_nil] using h2
  have h3 := mem_piRecIHs_appMany (Pval := interp σ P ρ γ) h2' hrs_len (by simp) hihs_len
    (fun vs => by
      rw [Tm.shiftBy, Tm.shiftBy, interp_ren, interp_ren]
      have hγ : extList (extList γ nr) (rs ++ [] ++ vs) = extList γ (nr ++ rs ++ vs) := by
        simp [extList_append]
      rw [hγ]
      have harg : (fun n => extList γ (nr ++ rs ++ vs) (n + ((instParams ps cdecl.nonRec).length + cdecl.numRec) + vs.length)) = γ := by
        funext n
        rw [extList_lookup]
        have hlenv : (nr ++ rs ++ vs).length = (instParams ps cdecl.nonRec).length + cdecl.numRec + vs.length := by
          simp only [List.length_append, hq, hrs_len]
        have hrev : (nr ++ rs ++ vs).reverse.length = (nr ++ rs ++ vs).length := List.length_reverse
        have hge : (nr ++ rs ++ vs).reverse.length ≤ n + ((instParams ps cdecl.nonRec).length + cdecl.numRec) + vs.length := by
          rw [hrev, hlenv]; omega
        rw [List.getElem?_eq_none hge]
        dsimp only
        congr 1; rw [hlenv]; omega
      rw [harg]; rfl)
    (fun j hj => by simpa using hihs_mem j hj)
  rw [appMany_append, appMany_append]
  have hExtAll : extList (extList γ nr) (rs ++ [] ++ ihs) = extList γ (nr ++ rs ++ ihs) := by
    simp [extList_append]
  rw [hExtAll] at h3
  have hTot : (instParams ps cdecl.nonRec).length + cdecl.numRec + cdecl.numRec =
      (nr ++ rs ++ ihs).length := by
    simp only [List.length_append, hq, hrs_len, hihs_len]
  have hPfinal : interp σ (P.shiftBy ((instParams ps cdecl.nonRec).length + cdecl.numRec + cdecl.numRec))
      ρ (extList γ (nr ++ rs ++ ihs)) = interp σ P ρ γ := by
    rw [hTot]; exact interp_shiftBy σ P ρ γ (nr ++ rs ++ ihs)
  have hArgsFinal : interpList σ (varListRev cdecl.numRec ((instParams ps cdecl.nonRec).length + cdecl.numRec))
      ρ (extList γ (nr ++ rs ++ ihs)) = nr ++ rs := by
    have hvarEq : varListRev cdecl.numRec ((instParams ps cdecl.nonRec).length + cdecl.numRec) =
        varListRev ihs.length (nr ++ rs).length := by
      rw [hihs_len, List.length_append, hq, hrs_len]
    rw [hvarEq]
    exact interpList_varListRev σ ρ γ (nr ++ rs) ihs
  have hCtorFinal : interp σ (.ctor d c
      (Tm.renList (· + ((instParams ps cdecl.nonRec).length + cdecl.numRec + cdecl.numRec)) id ps)
      (varListRev cdecl.numRec ((instParams ps cdecl.nonRec).length + cdecl.numRec)))
      ρ (extList γ (nr ++ rs ++ ihs)) = ctorVal c nr rs := by
    change (match σ d with
      | some (.dataVal ds) =>
          match ds.nonRecLen[c]? with
          | some q => ctorVal c ((interpList σ _ ρ _).take q) ((interpList σ _ ρ _).drop q)
          | none => ZF.empty
      | _ => ZF.empty) = ctorVal c nr rs
    simp only [hσd, hnl, hArgsFinal, List.take_left' hnr_len, List.drop_left' hnr_len]
  change appMany (appMany (appMany mc nr) rs) ihs ∈ El (appVal _ _) at h3
  rw [hPfinal, hCtorFinal] at h3
  exact h3

/-- Inductive elimination on `dataStage`: every stage element maps into `El (appVal P v)`. -/
theorem dataElimVal_mem_El {σ : SigEnv} {ρ : Nat → I.M4} {γ : Nat → V}
    {d : Nat} {dd : DataDecl} {ds : DataSem} {ps ms : TmList} {P : Tm}
    (hσd : σ d = some (.dataVal ds))
    (hnl : ds.nonRecLen = dd.ctors.map (·.nonRec.length))
    (hsl : SpecLists (ds.specOf (interpList σ ps ρ γ)))
    (hspec : ∀ (c : Nat) (cdecl : CtorDecl), dd.ctors[c]? = some cdecl →
      (ds.specOf (interpList σ ps ρ γ))[c]? =
        some (teleSet σ ρ cdecl.nonRec (extList γ (interpList σ ps ρ γ)), cdecl.numRec))
    (hspec_len : (ds.specOf (interpList σ ps ρ γ)).length = dd.ctors.length)
    (hms : ∀ (c : Nat) (cdecl : CtorDecl), dd.ctors[c]? = some cdecl →
      (interpList σ ms ρ γ).getD c ZF.empty ∈ El (interp σ (methodType d c ps cdecl P) ρ γ)) :
    ∀ n v, v ∈ dataStage (ds.specOf (interpList σ ps ρ γ)) n →
      dataElimVal (ds.specOf (interpList σ ps ρ γ)) (interpList σ ms ρ γ) v ∈
        El (appVal (interp σ P ρ γ) v)
  | 0, v, hv => absurd hv (ZF.not_mem_empty v)
  | n + 1, v, hv => by
    obtain ⟨c, NR, m, hc, hvc⟩ := mem_unionCtors.1 hv
    obtain ⟨nrv, hnrv, rs, hlen, hrs, rfl⟩ := mem_ctorStep.1 hvc
    have hclt : c < dd.ctors.length := by
      have h1 : c < (ds.specOf (interpList σ ps ρ γ)).length :=
        (List.getElem?_eq_some_iff.1 hc).1
      omega
    let cdecl : CtorDecl := dd.ctors[c]'hclt
    have hcdecl : dd.ctors[c]? = some cdecl := List.getElem?_eq_getElem hclt
    have hsp := hspec c cdecl hcdecl
    rw [hc] at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
    obtain ⟨nr, _, rfl⟩ := teleSet_is_lists σ ρ cdecl.nonRec _ nrv hnrv
    change dataElimVal (ds.specOf (interpList σ ps ρ γ)) (interpList σ ms ρ γ) (ctorVal (0 + c) nr rs) ∈ _
    simp only [Nat.zero_add]
    have hrsEl : ∀ r ∈ rs, r ∈ dataEl (ds.specOf (interpList σ ps ρ γ)) := fun r hr =>
      mem_dataEl.2 ⟨n, hrs r hr⟩
    rw [dataElimVal_ctorVal hsl _ hc hnrv hlen hrsEl]
    have hnlc : ds.nonRecLen[c]? = some cdecl.nonRec.length := by
      rw [hnl, List.getElem?_map, hcdecl]; rfl
    refine mem_methodType_appMany hσd hnlc (hms c cdecl hcdecl) hnrv hlen
      (fun r hr => by simp only [interp, hσd, El_dataC]; exact hrsEl r hr)
      (by simp [hlen])
      (fun j hj => by
        simp only [List.getElem_map]
        exact dataElimVal_mem_El hσd hnl hsl hspec hspec_len hms n
          (rs[j]'(by omega)) (hrs _ (List.getElem_mem (by omega))))

end LyrenSoundness.F1
