import LyrenSoundness.F2.Core
import LyrenSoundness.F2.NumbersBridge
import Model.Minimal
import Model.Whnf.Canon2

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

/-! ## Stage 7: Canonicity for `Bool` and `Nat` in F2 -/

private theorem lookup_prelude {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    {k : Nat} (hk : k < f2Prelude.length) : S[k]? = f2Prelude[k]? := by
  have h1 : (S.take f2Prelude.length)[k]? = S[k]? := List.getElem?_take_of_lt hk
  rw [← h1, hExt]

private theorem canon_bool_cases {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (hWf : WfSig S) {t' : Tm} (hc : Canon S boolIdx t') :
    t' = bfalse ∨ t' = btrue := by
  have hBool : S[boolIdx]? = some (.data boolDecl) := lookup_prelude hExt (by decide)
  have hBoolTy : HasTy S 0 .one [] BoolTy (.univ 0) :=
    .data hBool (by decide) (.nil (.nil trivial))
  cases hc with
  | hcomp hD hHIT _ =>
    rw [hBool] at hD; cases hD
    simp [boolDecl, DataDecl.isHIT] at hHIT
  | con hD hC _ _ _ hty =>
    rename_i D c C L rs _ _ _
    rw [hBool] at hD; cases hD
    have hInv := Model.Whnf.con_inv hWf hBool hC hty hBoolTy
    have hrs : rs.length = C.dims := hInv.2.2.2.1
    have hL : L.length = C.args.length := hInv.2.2.2.2.2.1
    match c, hC with
    | 0, hC =>
      simp [boolDecl] at hC; cases hC
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero hL
      have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero hrs
      subst hL0; subst hrs0; exact Or.inl rfl
    | 1, hC =>
      simp [boolDecl] at hC; cases hC
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero hL
      have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero hrs
      subst hL0; subst hrs0; exact Or.inr rfl
    | _ + 2, hC =>
      simp [boolDecl] at hC

private theorem canon_nat_numeral {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (hWf : WfSig S) {t' : Tm} (hc : Canon S natIdx t') :
    ∃ n : Nat, t' = natLit n := by
  have hNat : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
  have hNatTy : HasTy S 0 .one [] NatTy (.univ 0) :=
    .data hNat (by decide) (.nil (.nil trivial))
  induction hc with
  | hcomp hD hHIT _ =>
    rw [hNat] at hD; cases hD
    simp [natDecl, DataDecl.isHIT] at hHIT
  | con hD hC _ _ _ hty ih =>
    rename_i D c C L rs _ _ _
    rw [hNat] at hD; cases hD
    have hInv := Model.Whnf.con_inv hWf hNat hC hty hNatTy
    have hrs : rs.length = C.dims := hInv.2.2.2.1
    have hL : L.length = C.args.length := hInv.2.2.2.2.2.1
    match c, hC with
    | 0, hC =>
      simp [natDecl] at hC; cases hC
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero hL
      have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero hrs
      subst hL0; subst hrs0; exact ⟨0, rfl⟩
    | 1, hC =>
      simp [natDecl] at hC; cases hC
      have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero hrs
      subst hrs0
      match L, hL, ih with
      | [m], _, ih =>
        obtain ⟨n, rfl⟩ := ih 0 (by simp) (by decide)
        exact ⟨n + 1, rfl⟩
    | _ + 2, hC =>
      simp [natDecl] at hC

/-- **Boolean canonicity (Stage 7):** in any well-formed F2 signature extending `f2Prelude`,
    every closed term of type `Bool` is judgmentally equal to `bfalse` or `btrue`. -/
theorem canonicity_bool {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (hWf : WfSig S) (t : Tm) (ht : HasTy S 0 .one [] t BoolTy) :
    EqTm S 0 .one [] t bfalse BoolTy ∨ EqTm S 0 .one [] t btrue BoolTy := by
  have hBool : S[boolIdx]? = some (.data boolDecl) := lookup_prelude hExt (by decide)
  obtain ⟨t', heq, hcan⟩ := Model.Whnf.canonicity S boolIdx boolDecl t hWf hBool rfl ht
  rcases canon_bool_cases hExt hWf hcan with rfl | rfl
  · exact Or.inl heq
  · exact Or.inr heq

/-- **Natural number canonicity (Stage 7):** in any well-formed F2 signature extending
    `f2Prelude`, every closed term of type `Nat` is judgmentally equal to a numeral `natLit n`. -/
theorem canonicity_nat {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (hWf : WfSig S) (t : Tm) (ht : HasTy S 0 .one [] t NatTy) :
    ∃ n : Nat, EqTm S 0 .one [] t (natLit n) NatTy := by
  have hNat : S[natIdx]? = some (.data natDecl) := lookup_prelude hExt (by decide)
  obtain ⟨t', heq, hcan⟩ := Model.Whnf.canonicity S natIdx natDecl t hWf hNat rfl ht
  obtain ⟨n, rfl⟩ := canon_nat_numeral hExt hWf hcan
  exact ⟨n, heq⟩

/-- Boolean canonicity for any user unit accepted by `F2.checkUnit`. -/
theorem checker_canonicity_bool {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) (t : Tm) (ht : HasTy (f2Prelude ++ decls) 0 .one [] t BoolTy) :
    EqTm (f2Prelude ++ decls) 0 .one [] t bfalse BoolTy ∨
    EqTm (f2Prelude ++ decls) 0 .one [] t btrue BoolTy :=
  canonicity_bool List.take_left (checkUnit_sound ok) t ht

/-- Natural number canonicity for any user unit accepted by `F2.checkUnit`. -/
theorem checker_canonicity_nat {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) (t : Tm) (ht : HasTy (f2Prelude ++ decls) 0 .one [] t NatTy) :
    ∃ n : Nat, EqTm (f2Prelude ++ decls) 0 .one [] t (natLit n) NatTy :=
  canonicity_nat List.take_left (checkUnit_sound ok) t ht

/--
info: 'Audit.F2.canonicity_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms canonicity_bool

/--
info: 'Audit.F2.canonicity_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms canonicity_nat

/--
info: 'Audit.F2.checker_canonicity_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms checker_canonicity_bool

/--
info: 'Audit.F2.checker_canonicity_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms checker_canonicity_nat

/-! ## Additional F2 consistency & canonicity theorems (`true ≠ false`, `a > b`, `U32`) -/

/-- No closed proof of `true = false` exists in any well-formed F2 signature extending `f2Prelude`. -/
theorem consistent_true_eq_false {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (hWf : WfSig S) (p : Tm) :
    ¬ HasTy S 0 .one [] p (Tm.pathC BoolTy btrue bfalse) := fun hp =>
  Model.consistent S _ hWf (true_eq_false_to_all hExt hp)

/-- No closed proof of `true = false` exists in any unit accepted by `F2.checkUnit`. -/
theorem checker_consistent_true_eq_false {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) (p : Tm) :
    ¬ HasTy (f2Prelude ++ decls) 0 .one [] p (Tm.pathC BoolTy btrue bfalse) :=
  consistent_true_eq_false List.take_left (checkUnit_sound ok) p

/-- For *every* false numeric inequality `b < a`, no closed term proves `a ≤ b` in F2. -/
theorem consistent_le_gt {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (hWf : WfSig S) {a b : Nat} (h : b < a) (t : Tm) :
    ¬ HasTy S 0 .one [] t (leApp (natLit a) (natLit b)) := fun ht =>
  Model.consistent S _ hWf (le_gt_to_all hExt h ht)

/-- For *every* inequality refuted by `LyrenSoundness.refuted`, no closed term proves
    it in any F2 unit accepted by `F2.checkUnit`. -/
theorem checker_consistent_refuted_order {α : Type} {conv : α → α → Bool} {ρ : α → Nat}
    (hr : LyrenSoundness.Respects conv ρ) {x y : LyrenSoundness.Num α}
    (href : LyrenSoundness.refuted conv x y = true)
    {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) (t : Tm) :
    ¬ HasTy (f2Prelude ++ decls) 0 .one [] t
        (leApp (natLit (x.value ρ)) (natLit (y.value ρ))) := fun ht =>
  Model.consistent _ _ (checkUnit_sound ok)
    (refuted_order_to_all hr href List.take_left ht)

private theorem canon_u32_numeral {S : Sig} (hExt : S.take f2Prelude.length = f2Prelude)
    (hWf : WfSig S) {t' : Tm} (hc : Canon S u32Idx t') :
    ∃ n : Nat, t' = u32Lit n := by
  have hU32 : S[u32Idx]? = some (.data u32Decl) := lookup_prelude hExt (by decide)
  have hU32Ty : HasTy S 0 .one [] U32Ty (.univ 0) :=
    .data hU32 (by decide) (.nil (.nil trivial))
  induction hc with
  | hcomp hD hHIT _ =>
    rw [hU32] at hD; cases hD
    simp [u32Decl, DataDecl.isHIT] at hHIT
  | con hD hC _ _ _ hty ih =>
    rename_i D c C L rs _ _ _
    rw [hU32] at hD; cases hD
    have hInv := Model.Whnf.con_inv hWf hU32 hC hty hU32Ty
    have hrs : rs.length = C.dims := hInv.2.2.2.1
    have hL : L.length = C.args.length := hInv.2.2.2.2.2.1
    match c, hC with
    | 0, hC =>
      simp [u32Decl] at hC; cases hC
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero hL
      have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero hrs
      subst hL0; subst hrs0; exact ⟨0, rfl⟩
    | 1, hC =>
      simp [u32Decl] at hC; cases hC
      have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero hrs
      subst hrs0
      match L, hL, ih with
      | [m], _, ih =>
        obtain ⟨n, rfl⟩ := ih 0 (by simp) (by decide)
        exact ⟨n + 1, rfl⟩
    | _ + 2, hC =>
      simp [u32Decl] at hC

/-- **`U32` canonicity (Stage 7):** every closed `t : U32` in an accepted F2 unit is
    judgmentally equal to a numeral `u32Lit n`. -/
theorem checker_canonicity_u32 {decls : List Entry} {h : PLift (WfSig (f2Prelude ++ decls))}
    (ok : checkUnit decls = .ok h) (t : Tm) (ht : HasTy (f2Prelude ++ decls) 0 .one [] t U32Ty) :
    ∃ n : Nat, EqTm (f2Prelude ++ decls) 0 .one [] t (u32Lit n) U32Ty := by
  have hExt : (f2Prelude ++ decls).take f2Prelude.length = f2Prelude := List.take_left
  have hU32 : (f2Prelude ++ decls)[u32Idx]? = some (.data u32Decl) := lookup_prelude hExt (by decide)
  obtain ⟨t', heq, hcan⟩ := Model.Whnf.canonicity _ u32Idx u32Decl t (checkUnit_sound ok) hU32 rfl ht
  obtain ⟨n, rfl⟩ := canon_u32_numeral hExt (checkUnit_sound ok) hcan
  exact ⟨n, heq⟩

/--
info: 'Audit.F2.checker_consistent_true_eq_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms checker_consistent_true_eq_false

/--
info: 'Audit.F2.consistent_le_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms consistent_le_gt

/--
info: 'Audit.F2.checker_consistent_refuted_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms checker_consistent_refuted_order

/--
info: 'Audit.F2.checker_canonicity_u32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms checker_canonicity_u32

end Audit.F2
