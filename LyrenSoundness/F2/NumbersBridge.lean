import LyrenSoundness.F2.Core
import LyrenSoundness.Numbers.Orders

/-!
# Bridge from `LyrenSoundness.Numbers` and `Bool` Discrimination into F2

Proves, in *any* well-formed F2 signature `S` extending `f2Prelude` (zero `sorry`,
`[propext, Quot.sound]` only):

1. **General order reduction (`le_zero_eq_unit`, `le_succ_zero_eq_empty`, `le_succ_succ_eq`):**
   - `le a b ≡ Unit` whenever `a ≤ b`, so `unitVal : le a b` (`le_le_inhabited`).
   - `le a b ≡ Empty` whenever `b < a` (`le_gt_eq_empty`), yielding `(A : U₀) → A`
     (`le_gt_to_all`), which generalizes `le10_to_all` to *every* false numeral inequality.
2. **Connection to Lyren's `Numbers` rules (`proves_order_inhabited`, `refuted_order_to_all`):**
   - Every closed inequality proved by `Numbers.Proves` is inhabited in F2.
   - Every closed inequality refuted by `Numbers.refuted` yields `(A : U₀) → A` in F2
     (hence uninhabited in `Audit.F2` on Kubus's cubical sets model).
3. **`Bool` discrimination (`true_eq_false_to_all`):**
   - Any closed path `p : Path Bool btrue bfalse` transports `unitVal` from `Unit` to `Empty`,
     yielding `(A : U₀) → A` (hence `true = false` is uninhabited in `Audit.F2`).
-/

namespace LyrenSoundness.F2

open KubusCore

private theorem lookup_prelude {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {k : Nat} (hk : k < f2Prelude.length) : S[k]? = f2Prelude[k]? := by
  have h1 : (S.take f2Prelude.length)[k]? = S[k]? := List.getElem?_take_of_lt hk
  rw [← h1, hExt]

private theorem wf_nil {S : Sig} : Wf S 0 .one [] := .nil trivial

theorem natLit_hasTy {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) :
    ∀ n : Nat, HasTy S 0 .one [] (natLit n) NatTy
  | 0 =>
    let hNatDecl : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
    let hNatTy : HasTy S 0 .one [] NatTy (.univ 0) := .data hNatDecl (by decide) (.nil wf_nil)
    .con hNatDecl (c := 0) rfl rfl hNatTy (.nil wf_nil) rfl (by simp)
  | n + 1 =>
    let hNatDecl : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
    let hNatTy : HasTy S 0 .one [] NatTy (.univ 0) := .data hNatDecl (by decide) (.nil wf_nil)
    .con hNatDecl (c := 1) rfl rfl hNatTy (.cons (natLit_hasTy hExt n) (.nil wf_nil)) rfl (by simp)

private theorem leStepBranch_hasTy {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) :
    HasTy S 0 .one [] leStepBranch
      (.arrow NatTy (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0)))) := by
  have hEmptyDecl : S[emptyIdx]? = some (.data Base.emptySum) := lookup_prelude hExt (by decide)
  have hNatDecl : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
  have hNatTy : HasTy S 0 .one [] NatTy (.univ 0) := .data hNatDecl (by decide) (.nil wf_nil)
  have hW1 : Wf S 0 .one [NatTy] := .cons hNatTy
  have hNat1 : HasTy S 0 .one [NatTy] NatTy (.univ 0) := .wk hNatTy hNatTy
  have hArrNatU0_1 : HasTy S 0 .one [NatTy] (.arrow NatTy (.univ 0)) (.univ 1) :=
    .pi (.cumul (by decide) hNat1) (.univ (by decide) (.cons hNat1))
  have hW2 : Wf S 0 .one [.arrow NatTy (.univ 0), NatTy] := .cons hArrNatU0_1
  have hNat2 : HasTy S 0 .one [.arrow NatTy (.univ 0), NatTy] NatTy (.univ 0) :=
    .wk hArrNatU0_1 hNat1
  have hW3 : Wf S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy] := .cons hNat2
  have hNat3 : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy] NatTy (.univ 0) :=
    .wk hNat2 hNat2
  have hEmpty3 : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy] EmptyTy (.univ 0) :=
    .data hEmptyDecl (by decide) (.nil hW3)
  have hVarY : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy] (.var 0) NatTy :=
    .var hW3 rfl
  have hMotive : HasTy S 0 .one (NatTy :: [NatTy, .arrow NatTy (.univ 0), NatTy]) (.univ 0) (.univ 1) :=
    .univ (by decide) (.cons hNat3)
  have hW4 : Wf S 0 .one [NatTy, NatTy, .arrow NatTy (.univ 0), NatTy] := .cons hNat3
  have hU0_4 : HasTy S 0 .one [NatTy, NatTy, .arrow NatTy (.univ 0), NatTy] (.univ 0) (.univ 1) :=
    .univ (by decide) hW4
  have hW5 : Wf S 0 .one [.univ 0, NatTy, NatTy, .arrow NatTy (.univ 0), NatTy] := .cons hU0_4
  have hVarIh5 : HasTy S 0 .one [.univ 0, NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
      (.var 3) (.arrow NatTy (.univ 0)) := .var hW5 rfl
  have hVarY'5 : HasTy S 0 .one [.univ 0, NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
      (.var 1) NatTy := .var hW5 rfl
  have hAppIhY' : HasTy S 0 .one [.univ 0, NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
      (.app (.var 3) (.var 1)) (.univ 0) := .app hVarIh5 hVarY'5
  have hPiU0U0 : HasTy S 0 .one [NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
      (.arrow (.univ 0) (.univ 0)) (.univ 1) :=
    .pi hU0_4 (.univ (by decide) hW5)
  have hLamIhY : HasTy S 0 .one [NatTy, NatTy, .arrow NatTy (.univ 0), NatTy]
      (.lam (.univ 0) (.app (.var 3) (.var 1))) (.arrow (.univ 0) (.univ 0)) :=
    .lam hPiU0U0 hAppIhY'
  have hPiBranch1 : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy]
      (.arrow NatTy (.arrow (.univ 0) (.univ 0))) (.univ 1) :=
    .pi (.cumul (by decide) hNat3) hPiU0U0
  have hBranch1 : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy]
      (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1))))
      (.arrow NatTy (.arrow (.univ 0) (.univ 0))) :=
    .lam hPiBranch1 hLamIhY
  have hInnerElim : HasTy S 0 .one [NatTy, .arrow NatTy (.univ 0), NatTy]
      (.elim natIdx .tnil (.univ 0)
        (.tcons EmptyTy
          (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
        (.var 0)) (.univ 0) :=
    .elim hNatDecl rfl hNat3 hMotive rfl rfl
      (fun c C b hc hb => by
        match c with
        | 0 => simp [natDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact hEmpty3
        | 1 => simp [natDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact hBranch1
        | c + 2 => simp [natDecl] at hc)
      (fun c C b k ψ e hc _ hbk => by
        match c with
        | 0 | 1 => simp [natDecl] at hc; subst hc; simp at hbk
        | c + 2 => simp [natDecl] at hc)
      hVarY
  have hArr2 : HasTy S 0 .one [.arrow NatTy (.univ 0), NatTy] (.arrow NatTy (.univ 0)) (.univ 1) :=
    .pi (.cumul (by decide) hNat2) (.univ (by decide) hW3)
  have hLamY := HasTy.lam hArr2 hInnerElim
  have hArr1 : HasTy S 0 .one [NatTy] (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0))) (.univ 1) :=
    .pi hArrNatU0_1 hArr2
  have hLamIh := HasTy.lam hArr1 hLamY
  have hArr0 : HasTy S 0 .one []
      (.arrow NatTy (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0)))) (.univ 1) :=
    .pi (.cumul (by decide) hNatTy) hArr1
  exact .lam hArr0 hLamIh

private def leElim (x : Tm) : Tm :=
  .elim natIdx .tnil (.arrow NatTy (.univ 0))
    (.tcons (.lam NatTy UnitTy) (.tcons leStepBranch .tnil)) x

private theorem le_const_eq_elim {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (a : Nat) :
    EqTm S 0 .one [] (.app (.const leIdx) (natLit a)) (leElim (natLit a)) (.arrow NatTy (.univ 0)) := by
  have hLeDecl : S[leIdx]? = some (.defn leBody leTy) := lookup_prelude hExt (by decide)
  have ha : HasTy S 0 .one [] (natLit a) NatTy := natLit_hasTy hExt a
  have hConstLe : HasTy S 0 .one [] (.const leIdx) leTy := .const wf_nil hLeDecl
  have hDeltaLe : EqTm S 0 .one [] (.const leIdx) leBody leTy := .delta hConstLe hLeDecl
  have h1 := EqTm.app hDeltaLe (.refl ha)
  have hBeta : EqTm S 0 .one [] (.app leBody (natLit a)) (leElim (natLit a)) (.arrow NatTy (.univ 0)) :=
    .piBeta (.eqR h1)
  exact .trans h1 hBeta

theorem le_zero_eq_unit {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) (b : Nat) :
    EqTm S 0 .one [] (leApp (natLit 0) (natLit b)) UnitTy (.univ 0) := by
  have hNatDecl : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
  have hb : HasTy S 0 .one [] (natLit b) NatTy := natLit_hasTy hExt b
  have h1 := le_const_eq_elim hExt 0
  have hRed : EqTm S 0 .one [] (leElim nzero) (.lam NatTy UnitTy) (.arrow NatTy (.univ 0)) :=
    .elimCon hNatDecl (c := 0) rfl rfl rfl rfl rfl (.nil wf_nil) (.eqR h1)
  have hApp := EqTm.app (.trans h1 hRed) (.refl hb)
  have hBeta : EqTm S 0 .one [] (.app (.lam NatTy UnitTy) (natLit b)) UnitTy (.univ 0) :=
    .piBeta (.eqR hApp)
  exact .trans hApp hBeta

private theorem natLit_ren (ρ : Nat → Nat) (δ : Nat → Nat) : ∀ n, (natLit n).ren ρ δ = natLit n
  | 0 => rfl
  | n + 1 => by simp [natLit, nsucc, Tm.ren, natLit_ren ρ δ n]

private theorem natLit_subst (σ : Nat → Tm) (τ : Nat → I) : ∀ n, (natLit n).subst σ τ = natLit n
  | 0 => rfl
  | n + 1 => by simp [natLit, nsucc, Tm.subst, natLit_subst σ τ n]

private theorem leElim_ren (ρ : Nat → Nat) (δ : Nat → Nat) (a : Nat) :
    (leElim (natLit a)).ren ρ δ = leElim (natLit a) := by
  simp [leElim, leStepBranch, NatTy, UnitTy, EmptyTy, Tm.arrow, Tm.shift, Tm.ren, Tm.upRen, natLit_ren]

private theorem leElim_subst (σ : Nat → Tm) (τ : Nat → I) (a : Nat) :
    (leElim (natLit a)).subst σ τ = leElim (natLit a) := by
  simp [leElim, leStepBranch, NatTy, UnitTy, EmptyTy, Tm.arrow, Tm.shift, Tm.ren, Tm.subst,
    Tm.up, natLit_subst]

private theorem le_succ_step {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (a b : Nat) :
    EqTm S 0 .one [] (leApp (natLit (a + 1)) (natLit b))
      (.elim natIdx .tnil (.univ 0)
        (.tcons EmptyTy
          (.tcons (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1)))) .tnil))
        (natLit b))
      (.univ 0) := by
  have hNatDecl : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
  have ha : HasTy S 0 .one [] (natLit a) NatTy := natLit_hasTy hExt a
  have hb : HasTy S 0 .one [] (natLit b) NatTy := natLit_hasTy hExt b
  have h1 := le_const_eq_elim hExt (a + 1)
  have hRed : EqTm S 0 .one [] (leElim (natLit (a + 1)))
      (.app (.app leStepBranch (natLit a)) (leElim (natLit a))) (.arrow NatTy (.univ 0)) :=
    .elimCon hNatDecl (c := 1) rfl rfl rfl rfl rfl (.cons ha (.nil wf_nil)) (.eqR h1)
  have hStep1Ty : HasTy S 0 .one [] (.app leStepBranch (natLit a))
      (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0))) :=
    .app (leStepBranch_hasTy hExt) ha
  have hBeta1 : EqTm S 0 .one [] (.app leStepBranch (natLit a))
      (.lam (.arrow NatTy (.univ 0))
        (.lam NatTy
          (.elim natIdx .tnil (.univ 0)
            (.tcons EmptyTy
              (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
            (.var 0))))
      (.arrow (.arrow NatTy (.univ 0)) (.arrow NatTy (.univ 0))) :=
    .piBeta hStep1Ty
  have hElimATy : HasTy S 0 .one [] (leElim (natLit a)) (.arrow NatTy (.univ 0)) :=
    .eqR (le_const_eq_elim hExt a)
  have hApp1 := EqTm.app hBeta1 (.refl hElimATy)
  have hBeta2 : EqTm S 0 .one []
      (.app (.lam (.arrow NatTy (.univ 0))
        (.lam NatTy
          (.elim natIdx .tnil (.univ 0)
            (.tcons EmptyTy
              (.tcons (.lam NatTy (.lam (.univ 0) (.app (.var 3) (.var 1)))) .tnil))
            (.var 0)))) (leElim (natLit a)))
      (.lam NatTy
        (.elim natIdx .tnil (.univ 0)
          (.tcons EmptyTy
            (.tcons (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1)))) .tnil))
          (.var 0)))
      (.arrow NatTy (.univ 0)) := by
    have h := EqTm.piBeta (.eqR hApp1)
    simpa [Tm.inst, Tm.subst, Tm.up, Tm.shift, Tm.arrow, NatTy, EmptyTy, leElim_ren] using h
  have hAppB := EqTm.app (.trans h1 (.trans hRed (.trans hApp1 hBeta2))) (.refl hb)
  have hBeta3 : EqTm S 0 .one []
      (.app (.lam NatTy
        (.elim natIdx .tnil (.univ 0)
          (.tcons EmptyTy
            (.tcons (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1)))) .tnil))
          (.var 0))) (natLit b))
      (.elim natIdx .tnil (.univ 0)
        (.tcons EmptyTy
          (.tcons (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1)))) .tnil))
        (natLit b))
      (.univ 0) := by
    have h := EqTm.piBeta (.eqR hAppB)
    simpa [Tm.inst, Tm.subst, Tm.up, Tm.shift, Tm.arrow, NatTy, EmptyTy, leElim_subst] using h
  exact .trans hAppB hBeta3

theorem le_succ_zero_eq_empty {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) (a : Nat) :
    EqTm S 0 .one [] (leApp (natLit (a + 1)) (natLit 0)) EmptyTy (.univ 0) := by
  have hNatDecl : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
  have hStep := le_succ_step hExt a 0
  have hRed : EqTm S 0 .one []
      (.elim natIdx .tnil (.univ 0)
        (.tcons EmptyTy
          (.tcons (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1)))) .tnil))
        nzero)
      EmptyTy (.univ 0) :=
    .elimCon hNatDecl (c := 0) rfl rfl rfl rfl rfl (.nil wf_nil) (.eqR hStep)
  exact .trans hStep hRed

theorem le_succ_succ_eq {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) (a b : Nat) :
    EqTm S 0 .one [] (leApp (natLit (a + 1)) (natLit (b + 1)))
      (leApp (natLit a) (natLit b)) (.univ 0) := by
  have hNatDecl : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
  have hb : HasTy S 0 .one [] (natLit b) NatTy := natLit_hasTy hExt b
  have hStep := le_succ_step hExt a (b + 1)
  have hRed := EqTm.elimCon hNatDecl (c := 1) rfl rfl rfl rfl rfl
    (.cons hb (.nil wf_nil)) (.eqR hStep)
  have hInnerElimTy : HasTy S 0 .one []
      (.elim natIdx .tnil (.univ 0)
        (.tcons EmptyTy
          (.tcons (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1)))) .tnil))
        (natLit b)) (.univ 0) := .eqR (le_succ_step hExt a b)
  have hBranchTy : HasTy S 0 .one []
      (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1))))
      (.arrow NatTy (.arrow (.univ 0) (.univ 0))) := by
    have hElimATy : HasTy S 0 .one [] (leElim (natLit a)) (.arrow NatTy (.univ 0)) :=
      .eqR (le_const_eq_elim hExt a)
    have hNatTy : HasTy S 0 .one [] NatTy (.univ 0) := .data hNatDecl (by decide) (.nil wf_nil)
    have hW1 : Wf S 0 .one [NatTy] := .cons hNatTy
    have hU0_1 : HasTy S 0 .one [NatTy] (.univ 0) (.univ 1) := .univ (by decide) hW1
    have hW2 : Wf S 0 .one [.univ 0, NatTy] := .cons hU0_1
    have hElimA1 : HasTy S 0 .one [NatTy] (leElim (natLit a)) (.arrow NatTy (.univ 0)) := by
      have := HasTy.wk hNatTy hElimATy
      simpa [Tm.shift, leElim_ren] using this
    have hElimA2 : HasTy S 0 .one [.univ 0, NatTy] (leElim (natLit a)) (.arrow NatTy (.univ 0)) := by
      have := HasTy.wk hU0_1 hElimA1
      simpa [Tm.shift, leElim_ren] using this
    have hVar1 : HasTy S 0 .one [.univ 0, NatTy] (.var 1) NatTy := .var hW2 rfl
    have hApp := HasTy.app hElimA2 hVar1
    have hArr1 : HasTy S 0 .one [NatTy] (.arrow (.univ 0) (.univ 0)) (.univ 1) :=
      .pi hU0_1 (.univ (by decide) hW2)
    have hLam1 := HasTy.lam hArr1 hApp
    have hArr0 : HasTy S 0 .one [] (.arrow NatTy (.arrow (.univ 0) (.univ 0))) (.univ 1) :=
      .pi (.cumul (by decide) hNatTy) hArr1
    exact .lam hArr0 hLam1
  have hBeta1 : EqTm S 0 .one []
      (.app (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1)))) (natLit b))
      (.lam (.univ 0) (.app (leElim (natLit a)) (natLit b)))
      (.arrow (.univ 0) (.univ 0)) := by
    have h := EqTm.piBeta (.app hBranchTy hb)
    simpa [Tm.inst, Tm.subst, Tm.up, Tm.shift, Tm.arrow, leElim_subst, natLit_ren] using h
  have hApp2 := EqTm.app hBeta1 (.refl hInnerElimTy)
  have hBeta2 : EqTm S 0 .one []
      (.app (.lam (.univ 0) (.app (leElim (natLit a)) (natLit b)))
        (.elim natIdx .tnil (.univ 0)
          (.tcons EmptyTy
            (.tcons (.lam NatTy (.lam (.univ 0) (.app (leElim (natLit a)) (.var 1)))) .tnil))
          (natLit b)))
      (.app (leElim (natLit a)) (natLit b)) (.univ 0) := by
    have h := EqTm.piBeta (.eqR hApp2)
    simpa [Tm.inst, Tm.subst, Tm.arrow, Tm.shift, leElim_subst, natLit_subst] using h
  have hBack : EqTm S 0 .one [] (.app (leElim (natLit a)) (natLit b))
      (leApp (natLit a) (natLit b)) (.univ 0) :=
    .app (.symm (le_const_eq_elim hExt a)) (.refl hb)
  exact .trans hStep (.trans hRed (.trans hApp2 (.trans hBeta2 hBack)))

/-- For *every* `a > b`, `le a b ≡ Empty` in any F2 signature extending `f2Prelude`. -/
theorem le_gt_eq_empty {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) :
    ∀ {a b : Nat}, b < a → EqTm S 0 .one [] (leApp (natLit a) (natLit b)) EmptyTy (.univ 0)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | a + 1, 0, _ => le_succ_zero_eq_empty hExt a
  | a + 1, b + 1, h =>
    .trans (le_succ_succ_eq hExt a b) (le_gt_eq_empty hExt (Nat.lt_of_succ_lt_succ h))

/-- For *every* `a ≤ b`, `le a b ≡ Unit` in any F2 signature extending `f2Prelude`. -/
theorem le_le_eq_unit {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) :
    ∀ {a b : Nat}, a ≤ b → EqTm S 0 .one [] (leApp (natLit a) (natLit b)) UnitTy (.univ 0)
  | 0, b, _ => le_zero_eq_unit hExt b
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h =>
    .trans (le_succ_succ_eq hExt a b) (le_le_eq_unit hExt (Nat.le_of_succ_le_succ h))

/-- Any closed proof of a false numeric inequality `a ≤ b` (`b < a`) yields `(A : U₀) → A`. -/
theorem le_gt_to_all {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {a b : Nat} (h : b < a) {t : Tm} (ht : HasTy S 0 .one [] t (leApp (natLit a) (natLit b))) :
    HasTy S 0 .one []
      (.lam (.univ 0) (.elim emptyIdx .tnil (.var 1) .tnil t.shift))
      (.pi (.univ 0) (.var 0)) := by
  have hEmptyDecl : S[emptyIdx]? = some (.data Base.emptySum) := lookup_prelude hExt (by decide)
  exact Base.all_of_empty hEmptyDecl (.conv ht (le_gt_eq_empty hExt h))

/-- Any true numeric inequality `a ≤ b` is inhabited by `unitVal` in F2. -/
theorem le_le_inhabited {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {a b : Nat} (h : a ≤ b) :
    HasTy S 0 .one [] unitVal (leApp (natLit a) (natLit b)) := by
  have hUnitDecl : S[unitIdx]? = some (.data unitDecl) := lookup_prelude hExt (by decide)
  have hUnitTy : HasTy S 0 .one [] UnitTy (.univ 0) := .data hUnitDecl (by decide) (.nil wf_nil)
  have hUnit : HasTy S 0 .one [] unitVal UnitTy :=
    .con hUnitDecl (c := 0) rfl rfl hUnitTy (.nil wf_nil) rfl (by simp)
  exact .conv hUnit (.symm (le_le_eq_unit hExt h))

/-- **Bridge from `LyrenSoundness.Proves` to F2:** any inequality proved by Lyren's
    order rules is inhabited in F2 at every valuation of its variables. -/
theorem proves_order_inhabited {α : Type} {conv : α → α → Bool} {ρ : α → Nat}
    (hr : Respects conv ρ) {x y : Num α}
    (hp : Proves conv [] x y)
    {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude) :
    HasTy S 0 .one [] unitVal (leApp (natLit (x.value ρ)) (natLit (y.value ρ))) :=
  le_le_inhabited hExt (Proves.sound hr (by intro o ho; simp at ho) hp)

/-- **Bridge from `LyrenSoundness.refuted` to F2:** any inequality refuted by Lyren's
    refutation rule yields `(A : U₀) → A` in F2 at every valuation (hence uninhabited in `Audit.F2`). -/
theorem refuted_order_to_all {α : Type} {conv : α → α → Bool} {ρ : α → Nat}
    (hr : Respects conv ρ) {x y : Num α}
    (href : refuted conv x y = true)
    {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {t : Tm} (ht : HasTy S 0 .one [] t (leApp (natLit (x.value ρ)) (natLit (y.value ρ)))) :
    HasTy S 0 .one []
      (.lam (.univ 0) (.elim emptyIdx .tnil (.var 1) .tnil t.shift))
      (.pi (.univ 0) (.var 0)) := by
  have hnot : ¬ (x.value ρ ≤ y.value ρ) := refuted_sound hr href
  exact le_gt_to_all hExt (Nat.lt_of_not_le hnot) ht

/-! ## `Bool` discrimination: `true = false` yields `Empty` and `(A : U₀) → A` in F2 -/

/-- `P b := elim Bool (x. U₀) [Empty, Unit] b`: sends `bfalse` to `Empty` and `btrue` to `Unit`. -/
def boolToTy (b : Tm) : Tm :=
  .elim boolIdx .tnil (.univ 0) (.tcons EmptyTy (.tcons UnitTy .tnil)) b

theorem true_eq_false_to_empty {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {p : Tm} (hp : HasTy S 0 .one [] p (Tm.pathC BoolTy btrue bfalse)) :
    HasTy S 0 .one [] (.transp (boolToTy (.papp p.dshift (.var 0))) .zero unitVal) EmptyTy := by
  have hEmptyDecl : S[emptyIdx]? = some (.data Base.emptySum) := lookup_prelude hExt (by decide)
  have hUnitDecl : S[unitIdx]? = some (.data unitDecl) := lookup_prelude hExt (by decide)
  have hBoolDecl : S[boolIdx]? = some (.data boolDecl) := lookup_prelude hExt (by decide)
  have hEmptyTy : HasTy S 0 .one [] EmptyTy (.univ 0) := .data hEmptyDecl (by decide) (.nil wf_nil)
  have hUnitTy : HasTy S 0 .one [] UnitTy (.univ 0) := .data hUnitDecl (by decide) (.nil wf_nil)
  have hBoolTy : HasTy S 0 .one [] BoolTy (.univ 0) := .data hBoolDecl (by decide) (.nil wf_nil)
  have hUnit : HasTy S 0 .one [] unitVal UnitTy :=
    .con hUnitDecl (c := 0) rfl rfl hUnitTy (.nil wf_nil) rfl (by simp)
  -- Type the line `i. boolToTy (p @ i) : U₀` at stage `Ψ = 1`
  have hW1 : Wf S 1 .one [] := .nil trivial
  have hEmpty1 : HasTy S 1 .one [] EmptyTy (.univ 0) := .data hEmptyDecl (by decide) (.nil hW1)
  have hUnit1 : HasTy S 1 .one [] UnitTy (.univ 0) := .data hUnitDecl (by decide) (.nil hW1)
  have hBool1 : HasTy S 1 .one [] BoolTy (.univ 0) := .data hBoolDecl (by decide) (.nil hW1)
  have hp1 : HasTy S 1 .one [] p.dshift (Tm.pathC BoolTy btrue bfalse) := by
    have := HasTy.dwk (Ψ := 0) (Φ := .one) (Γ := []) hp
    simpa [Tm.pathC, BoolTy, btrue, bfalse, Tm.dshift, Tm.ren] using this
  have hpi : HasTy S 1 .one [] (.papp p.dshift (.var 0)) BoolTy := by
    have := HasTy.papp hp1 (r := .var 0) (by decide)
    simpa [BoolTy, Tm.dinst, Tm.dsubst, Tm.subst] using this
  have hMotive1 : HasTy S 1 .one [BoolTy] (.univ 0) (.univ 1) := .univ (by decide) (.cons hBool1)
  have hLine : HasTy S 1 .one [] (boolToTy (.papp p.dshift (.var 0))) (.univ 0) :=
    .elim hBoolDecl rfl hBool1 hMotive1 rfl rfl
      (fun c C b hc hb => by
        match c with
        | 0 => simp [boolDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact hEmpty1
        | 1 => simp [boolDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact hUnit1
        | c + 2 => simp [boolDecl] at hc)
      (fun c C b k ψ e hc _ hbk => by
        match c with
        | 0 | 1 => simp [boolDecl] at hc; subst hc; simp at hbk
        | c + 2 => simp [boolDecl] at hc)
      hpi
  -- Line at `0` converts to `UnitTy`, line at `1` converts to `EmptyTy`
  have hp0 : EqTm S 0 .one [] (.papp p .zero) btrue BoolTy := by
    have := EqTm.pathZero hp
    simpa [BoolTy, Tm.dinst, Tm.dsubst, Tm.subst] using this
  have hp1Eq : EqTm S 0 .one [] (.papp p .one) bfalse BoolTy := by
    have := EqTm.pathOne hp
    simpa [BoolTy, Tm.dinst, Tm.dsubst, Tm.subst] using this
  have hMotive0 : HasTy S 0 .one [BoolTy] (.univ 0) (.univ 1) := .univ (by decide) (.cons hBoolTy)
  have hElimCong : ∀ {b1 b2 : Tm}, EqTm S 0 .one [] b1 b2 BoolTy →
      EqTm S 0 .one [] (boolToTy b1) (boolToTy b2) (.univ 0) := fun {b1 b2} eb =>
    .elim hBoolDecl
      (.elim hBoolDecl rfl hBoolTy hMotive0 rfl rfl
        (fun c C b hc hb => by
          match c with
          | 0 => simp [boolDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact hEmptyTy
          | 1 => simp [boolDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact hUnitTy
          | c + 2 => simp [boolDecl] at hc)
        (fun c C b k ψ e hc _ hbk => by
          match c with
          | 0 | 1 => simp [boolDecl] at hc; subst hc; simp at hbk
          | c + 2 => simp [boolDecl] at hc)
        (.eqL eb))
      (.elim hBoolDecl rfl hBoolTy hMotive0 rfl rfl
        (fun c C b hc hb => by
          match c with
          | 0 => simp [boolDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact hEmptyTy
          | 1 => simp [boolDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact hUnitTy
          | c + 2 => simp [boolDecl] at hc)
        (fun c C b k ψ e hc _ hbk => by
          match c with
          | 0 | 1 => simp [boolDecl] at hc; subst hc; simp at hbk
          | c + 2 => simp [boolDecl] at hc)
        (.eqR eb))
      (.nil wf_nil) (.refl hMotive0) rfl rfl rfl
      (fun c C b b' hc hb hb' => by
        rw [hb] at hb'; cases hb'
        match c with
        | 0 => simp [boolDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact .refl hEmptyTy
        | 1 => simp [boolDecl] at hc; subst hc; simp [Tm.toList] at hb; subst hb; exact .refl hUnitTy
        | c + 2 => simp [boolDecl] at hc)
      eb
  have hLine0Eq : EqTm S 0 .one [] ((boolToTy (.papp p.dshift (.var 0))).dinst .zero) UnitTy (.univ 0) := by
    have h1 := hElimCong hp0
    have h2 : EqTm S 0 .one [] (boolToTy btrue) UnitTy (.univ 0) :=
      .elimCon hBoolDecl (c := 1) rfl rfl rfl rfl rfl (.nil wf_nil) (.eqR h1)
    have hdp : p.dshift.dinst .zero = p := KubusCore.Meta.dshift_dinst p .zero
    have hd : (boolToTy (.papp p.dshift (.var 0))).dinst .zero = boolToTy (.papp p .zero) := by
      simp only [boolToTy, EmptyTy, UnitTy, Tm.dinst, Tm.dsubst, Tm.subst, I.subst, I.inst0] at hdp ⊢
      rw [hdp]
    rw [hd]; exact .trans h1 h2
  have hLine1Eq : EqTm S 0 .one [] ((boolToTy (.papp p.dshift (.var 0))).dinst .one) EmptyTy (.univ 0) := by
    have h1 := hElimCong hp1Eq
    have h2 : EqTm S 0 .one [] (boolToTy bfalse) EmptyTy (.univ 0) :=
      .elimCon hBoolDecl (c := 0) rfl rfl rfl rfl rfl (.nil wf_nil) (.eqR h1)
    have hdp : p.dshift.dinst .one = p := KubusCore.Meta.dshift_dinst p .one
    have hd : (boolToTy (.papp p.dshift (.var 0))).dinst .one = boolToTy (.papp p .one) := by
      simp only [boolToTy, EmptyTy, UnitTy, Tm.dinst, Tm.dsubst, Tm.subst, I.subst, I.inst0] at hdp ⊢
      rw [hdp]
    rw [hd]; exact .trans h1 h2
  have hUnitAt0 : HasTy S 0 .one [] unitVal ((boolToTy (.papp p.dshift (.var 0))).dinst .zero) :=
    .conv hUnit (.symm hLine0Eq)
  have hEnt0 : I.Entails (cof I.one.shift I.zero.shift) .zero := by decide
  have hConst : EqTm S 1 (cof I.one.shift I.zero.shift) []
      (boolToTy (.papp p.dshift (.var 0)))
      ((boolToTy (.papp p.dshift (.var 0))).dinst .zero).dshift (.univ 0) := by
    have hL1 : HasTy S 1 (cof I.one.shift I.zero.shift) []
        (boolToTy (.papp p.dshift (.var 0))) (.univ 0) :=
      .restrict (by decide) (by decide) hLine
    have hR0 : HasTy S 0 .one [] ((boolToTy (.papp p.dshift (.var 0))).dinst .zero) (.univ 0) :=
      .eqL hLine0Eq
    have hR1 : HasTy S 1 (cof I.one.shift I.zero.shift) []
        ((boolToTy (.papp p.dshift (.var 0))).dinst .zero).dshift (.univ 0) :=
      .restrict (by decide) (by decide) (.dwk hR0)
    exact .absurd hEnt0 hL1 hR1
  have hTransp : HasTy S 0 .one []
      (.transp (boolToTy (.papp p.dshift (.var 0))) .zero unitVal)
      ((boolToTy (.papp p.dshift (.var 0))).dinst .one) :=
    .transp hLine (by decide) hConst hUnitAt0
  exact .conv hTransp hLine1Eq

/-- Any closed proof of `true = false` in an F2 signature extending `f2Prelude` yields `(A : U₀) → A`. -/
theorem true_eq_false_to_all {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {p : Tm} (hp : HasTy S 0 .one [] p (Tm.pathC BoolTy btrue bfalse)) :
    HasTy S 0 .one []
      (.lam (.univ 0) (.elim emptyIdx .tnil (.var 1) .tnil
        (Tm.transp (boolToTy (.papp p.dshift (.var 0))) .zero unitVal).shift))
      (.pi (.univ 0) (.var 0)) := by
  have hEmptyDecl : S[emptyIdx]? = some (.data Base.emptySum) := lookup_prelude hExt (by decide)
  exact Base.all_of_empty hEmptyDecl (true_eq_false_to_empty hExt hp)

end LyrenSoundness.F2
