import LyrenSoundness.F1.SoundLemmas

/-!
# Soundness and consistency of F1 (T1)

Proves that every derivable judgment in F1 holds in the set model (`sound_wf`, `sound_ty`,
`sound_eq`, `sound_tms`, `sound_recArgs`, `sound_methods`, `sound_unit`), using
`LyrenSoundness.Numbers` directly for normal-form arithmetic, order proofs, and refutations.

Derives the T1 consistency theorems:
- `consistent_le`: no closed term in a well-formed F1 unit proves `1 ≤ 0`
- `consistent_all`: no closed term in a well-formed F1 unit has type `(A : U₀) → A`
- `consistent_empty`: no closed term in a well-formed F1 unit inhabits an empty inductive type
-/

namespace LyrenSoundness.F1

open KubusCore KubusCore.Meta
open LyrenSoundness.SetModel

attribute [local instance] Classical.propDecidable

private theorem le_five {l : Nat} (h : l ≤ maxLevel) : l ≤ 5 := Nat.le_succ_of_le h
private theorem succ_le_five {l : Nat} (h : l ≤ maxLevel) : l + 1 ≤ 5 := Nat.succ_le_succ h
private theorem TyCode_univ0 : TyCode (univC 0) :=
  TyCode_of_WF (l := 1) (by decide) (WF_univ (by decide))

private theorem natElimVal_mem {σ : SigEnv} {ρ : Nat → I.M4} {γ : Nat → V} {P z s : Tm}
    (hz : interp σ z ρ γ ∈ El (appVal (interp σ P ρ γ) (natVal 0)))
    (hs : ∀ k : Nat, ∀ ih ∈ El (appVal (interp σ P ρ γ) (natVal k)),
      appVal (appVal (interp σ s ρ γ) (natVal k)) ih ∈
        El (appVal (interp σ P ρ γ) (natVal (k + 1)))) :
    ∀ n : Nat, natElimVal (interp σ z ρ γ) (interp σ s ρ γ) n ∈
      El (appVal (interp σ P ρ γ) (natVal n))
  | 0 => hz
  | n + 1 => hs n _ (natElimVal_mem hz hs n)

private theorem semTy_of_semEq_left {S : Sig} {Φ : I} {Γ : Ctx} {t u A : Tm}
    (h : SemEq S Φ Γ t u A) : SemTy S Φ Γ t A :=
  ⟨h.1, fun σ ρ γ hσ hρ hΦ hγ => by
    obtain ⟨hA, ht, _, _, hinv⟩ := h.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨hA, ht, fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).2.2⟩⟩⟩

private theorem semTy_natElim {S : Sig} {Φ : I} {Γ : Ctx} {P z s n : Tm} {l : Nat}
    (ihP : SemTy S Φ Γ P (.pi .nat (.univ l)))
    (ihz : SemTy S Φ Γ z (.app P (.natLit 0)))
    (ihs : SemTy S Φ Γ s (.pi .nat (.pi (.app P.shift (.var 0))
      (.app P.shift.shift (.natAdd (.var 1) (.natLit 1))))))
    (ihn : SemTy S Φ Γ n .nat) :
    SemTy S Φ Γ (.natElim P z s n) (.app P n) := by
  refine ⟨ihP.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
  obtain ⟨hPTy, hPm, hPinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, hzm, hzinv⟩ := ihz.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨hSTy, hsm, hsinv⟩ := ihs.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, hnm, hninv⟩ := ihn.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, hpiP⟩ := interp_pi_inv (TyCode_ne_empty hPTy)
  rw [hpiP, mem_El_piC] at hPm
  obtain ⟨fP, hfP, hPeq⟩ := hPm
  obtain ⟨nVal, hneq⟩ := mem_El_natC.1 hnm
  have hPappTy : TyCode (appVal (interp σ P ρ γ) (interp σ n ρ γ)) := by
    rw [hneq, hPeq]
    simp only [interp]
    rw [appVal_lamVal (mem_El_natC.2 ⟨nVal, rfl⟩)]
    have hBm := hfP (natVal nVal) (mem_El_natC.2 ⟨nVal, rfl⟩)
    have hBWF := (WF_pi_inv (hpiP ▸ hPTy)).2 (natVal nVal) (mem_El_natC.2 ⟨nVal, rfl⟩)
    obtain ⟨hl, hUe⟩ := interp_univ_inv hBWF
    rw [hUe] at hBm
    exact TyCode_of_mem_univC hl hBm
  have hstep : ∀ k : Nat, ∀ ih ∈ El (appVal (interp σ P ρ γ) (natVal k)),
      appVal (appVal (interp σ s ρ γ) (natVal k)) ih ∈
        El (appVal (interp σ P ρ γ) (natVal (k + 1))) := by
    intro k ih hk
    obtain ⟨_, hpi1⟩ := interp_pi_inv (TyCode_ne_empty hSTy)
    rw [hpi1, mem_El_piC] at hsm
    obtain ⟨fs1, hfs1, hseq⟩ := hsm
    have hk_mem : natVal k ∈ El natC := mem_El_natC.2 ⟨k, rfl⟩
    have h1 := hfs1 (natVal k) hk_mem
    have hpi2Ty := (WF_pi_inv (hpi1 ▸ hSTy)).2 (natVal k) hk_mem
    obtain ⟨_, hpi2⟩ := interp_pi_inv (TyCode_ne_empty hpi2Ty)
    rw [hpi2, mem_El_piC] at h1
    obtain ⟨fs2, hfs2, hfs1eq⟩ := h1
    have hdom : interp σ (.app P.shift (.var 0)) ρ (extE γ (natVal k)) =
        appVal (interp σ P ρ γ) (natVal k) := by
      simp only [interp, interp_shift, extE]
    have h2 := hfs2 ih (hdom.symm ▸ hk)
    have hcod : interp σ (.app P.shift.shift (.natAdd (.var 1) (.natLit 1))) ρ (extE (extE γ (natVal k)) ih) =
        appVal (interp σ P ρ γ) (natVal (k + 1)) := by
      simp only [interp, interp_shift, extE, natDecode_natVal]
    rw [hseq]
    simp only [interp]
    rw [appVal_lamVal hk_mem, hfs1eq, appVal_lamVal (hdom.symm ▸ hk)]
    exact hcod ▸ h2
  have hmem : natElimVal (interp σ z ρ γ) (interp σ s ρ γ) (natDecode (interp σ n ρ γ)) ∈
      El (appVal (interp σ P ρ γ) (interp σ n ρ γ)) := by
    rw [hneq, natDecode_natVal]
    exact natElimVal_mem hzm hstep nVal
  refine ⟨hPappTy, hmem, fun σ' ρ' γ' href => ?_⟩
  exact ⟨by simp only [interp, (hzinv σ' ρ' γ' href).1, (hsinv σ' ρ' γ' href).1, (hninv σ' ρ' γ' href).1],
    by simp only [interp, (hPinv σ' ρ' γ' href).1, (hninv σ' ρ' γ' href).1]⟩

private theorem semTy_boolElim {S : Sig} {Φ : I} {Γ : Ctx} {P t f b : Tm} {l : Nat}
    (ihP : SemTy S Φ Γ P (.pi .bool (.univ l)))
    (iht : SemTy S Φ Γ t (.app P .btrue))
    (ihf : SemTy S Φ Γ f (.app P .bfalse))
    (ihb : SemTy S Φ Γ b .bool) :
    SemTy S Φ Γ (.boolElim P t f b) (.app P b) := by
  refine ⟨ihP.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
  obtain ⟨hPTy, hPm, hPinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, htm, htinv⟩ := iht.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, hfm, hfinv⟩ := ihf.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, hbm, hbinv⟩ := ihb.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, hpiP⟩ := interp_pi_inv (TyCode_ne_empty hPTy)
  rw [hpiP, mem_El_piC] at hPm
  obtain ⟨fP, hfP, hPeq⟩ := hPm
  have hPappTy : TyCode (appVal (interp σ P ρ γ) (interp σ b ρ γ)) := by
    rw [hPeq, appVal_lamVal hbm]
    have hBm := hfP _ hbm
    have hBWF := (WF_pi_inv (hpiP ▸ hPTy)).2 _ hbm
    obtain ⟨hl, hUe⟩ := interp_univ_inv hBWF
    rw [hUe] at hBm
    exact TyCode_of_mem_univC hl hBm
  have hne : boolVal false ≠ boolVal true := fun h => by cases boolVal_inj h
  rcases mem_El_boolC.1 hbm with hbT | hbF
  · refine ⟨hPappTy, by simp only [interp, hbT, ite_true]; exact htm, fun σ' ρ' γ' href => ?_⟩
    have hbe := (hbinv σ' ρ' γ' href).1
    exact ⟨by simp only [interp, ← hbe, hbT, ite_true]; exact (htinv σ' ρ' γ' href).1,
      by simp only [interp, (hPinv σ' ρ' γ' href).1, hbe]⟩
  · refine ⟨hPappTy, by simp only [interp, hbF, if_neg hne, ite_true]; exact hfm,
      fun σ' ρ' γ' href => ?_⟩
    have hbe := (hbinv σ' ρ' γ' href).1
    exact ⟨by simp only [interp, ← hbe, hbF, if_neg hne, ite_true]; exact (hfinv σ' ρ' γ' href).1,
      by simp only [interp, (hPinv σ' ρ' γ' href).1, hbe]⟩

private theorem semTy_idRefl {S : Sig} {Φ : I} {Γ : Ctx} {A a : Tm} {l : Nat}
    (ihA : SemTy S Φ Γ A (.univ l)) (iha : SemTy S Φ Γ a A) :
    SemTy S Φ Γ (.idRefl A a) (.idTy A a a) := by
  refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
  obtain ⟨hU', hAm, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
  rw [hUe] at hAm
  have hATy := TyCode_of_mem_univC hl hAm
  obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
  refine ⟨by simp only [interp, if_pos hATy]; exact TyCode_of_WF (le_five hl) (WF_idTy (WF_of_mem_univC hAm) ham ham),
    by simp only [interp, if_pos hATy, mem_El_idC]; exact ⟨trivial, trivial⟩,
    fun σ' ρ' γ' href => ?_⟩
  have hAe := (hAinv σ' ρ' γ' href).1
  have hae := (hainv σ' ρ' γ' href).1
  exact ⟨by simp only [interp, hae],
    by simp only [interp, if_pos (hAe ▸ hATy), hAe, hae]⟩

private theorem semTy_idElim {S : Sig} {Φ : I} {Γ : Ctx} {A a P d b p : Tm} {l l' : Nat}
    (ihA : SemTy S Φ Γ A (.univ l))
    (ihP : SemTy S Φ Γ P (.pi A (.pi (.idTy A.shift a.shift (.var 0)) (.univ l'))))
    (ihd : SemTy S Φ Γ d (.app (.app P a) (.idRefl A a)))
    (ihb : SemTy S Φ Γ b A)
    (ihp : SemTy S Φ Γ p (.idTy A a b)) :
    SemTy S Φ Γ (.idElim A a P d b p) (.app (.app P b) p) := by
  refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
  obtain ⟨hATy, hpm, hpinv⟩ := ihp.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, hid⟩ := interp_idTy_inv (TyCode_ne_empty hATy)
  rw [hid, mem_El_idC] at hpm
  obtain ⟨hpeq, hab⟩ := hpm
  obtain ⟨hDTy, hdm, hdinv⟩ := ihd.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, _, hPinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
  obtain ⟨_, _, hbinv⟩ := ihb.2 σ ρ γ hσ hρ hΦ hγ
  have htyEq : interp σ (.app (.app P b) p) ρ γ = interp σ (.app (.app P a) (.idRefl A a)) ρ γ := by
    simp only [interp, hab, hpeq]
  refine ⟨htyEq.symm ▸ hDTy, htyEq.symm ▸ hdm, fun σ' ρ' γ' href =>
    ⟨(hdinv σ' ρ' γ' href).1,
      by simp only [interp, (hPinv σ' ρ' γ' href).1, (hbinv σ' ρ' γ' href).1, (hpinv σ' ρ' γ' href).1]⟩⟩

/-! ## Helpers for `dinst`, `natElim`, and `dataBeta` -/

private theorem semWf_of_dshift {S : Sig} {Φ : I} : ∀ {Γ : Ctx},
    SemWf S Φ.shift Γ.dshift → SemWf S Φ Γ
  | [], _ => trivial
  | A :: Γ, h => by
    refine ⟨semWf_of_dshift h.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) (Ctx.dshift Γ) γ := (envOK_dshift ..).2 hγ
    obtain ⟨hAd, hAdinv⟩ := h.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    rw [interp_dshift] at hAd
    refine ⟨hAd, fun σ' ρ' γ' href => ?_⟩
    have he := hAdinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))
    rwa [interp_dshift, interp_dshift] at he

private theorem dataElimVal_inv_stage {spec : List (V × Nat)} {ms : List V} {v : V}
    (hne : dataElimVal spec ms v ≠ ZF.empty) : ∃ n, v ∈ dataStage spec n := by
  unfold dataElimVal at hne
  split at hne
  · next h => exact h
  · exact absurd rfl hne

private theorem toList_drop : ∀ (k : Nat) (xs : TmList),
    (xs.drop k).toList = xs.toList.drop k
  | 0, _ => rfl
  | _ + 1, .tnil => rfl
  | k + 1, .tcons _ tl => toList_drop k tl

private theorem dataBeta_eq {σ : SigEnv} {ρ : Nat → I.M4} {γ : Nat → V}
    {d c : Nat} {dd : DataDecl} {ds : DataSem} {cdecl : CtorDecl}
    {ps : TmList} {P : Tm} {ms args : TmList} {mc : Tm}
    (hσd : σ d = some (.dataVal ds))
    (hnl : ds.nonRecLen = dd.ctors.map (·.nonRec.length))
    (hsl : SpecLists (ds.specOf (interpList σ ps ρ γ)))
    (hc : dd.ctors[c]? = some cdecl)
    (hmc : ms.get? c = some mc)
    (hne : interp σ (.dataElim d ps P ms (.ctor d c ps args)) ρ γ ≠ ZF.empty) :
    interp σ (.dataElim d ps P ms (.ctor d c ps args)) ρ γ =
      interp σ (dataBetaRhs d ps P ms mc cdecl.nonRec.length args) ρ γ := by
  have hnlc : ds.nonRecLen[c]? = some cdecl.nonRec.length := by
    rw [hnl, List.getElem?_map, hc]; rfl
  simp only [interp, hσd, hnlc] at hne ⊢
  obtain ⟨n, hn⟩ := dataElimVal_inv_stage hne
  cases n with
  | zero => exact absurd hn (ZF.not_mem_empty _)
  | succ n =>
    obtain ⟨c', NR, m, hsp, hvc⟩ := mem_unionCtors.1 hn
    obtain ⟨nrv, hnrv, rs, hlen, hrs, hveq⟩ := mem_ctorStep.1 hvc
    have hmem : (NR, m) ∈ ds.specOf (interpList σ ps ρ γ) := List.mem_of_getElem? hsp
    obtain ⟨nr, rfl⟩ := hsl _ hmem nrv hnrv
    change ctorVal c ((interpList σ args ρ γ).take cdecl.nonRec.length)
      ((interpList σ args ρ γ).drop cdecl.nonRec.length) = ctorVal (0 + c') nr rs at hveq
    obtain ⟨hc_eq, hnr_eq, hrs_eq⟩ := ctorVal_inj hveq
    simp only [Nat.zero_add] at hc_eq
    subst hc_eq
    rw [hnr_eq, hrs_eq]
    have hrsEl : ∀ r ∈ rs, r ∈ dataEl (ds.specOf (interpList σ ps ρ γ)) := fun r hr =>
      mem_dataEl.2 ⟨n, hrs r hr⟩
    rw [dataElimVal_ctorVal hsl _ hsp hnrv hlen hrsEl]
    unfold dataBetaRhs
    rw [interp_apps, interpList_append, interpList_map]
    have hmc_eq : (interpList σ ms ρ γ).getD c ZF.empty = interp σ mc ρ γ := by
      rw [interpList_eq_toList_map]
      have hg : ms.toList[c]? = some mc := by rw [← TmList.get?_eq_toList]; exact hmc
      have hmap : (ms.toList.map fun t => interp σ t ρ γ)[c]? = some (interp σ mc ρ γ) := by
        rw [List.getElem?_map, hg]; rfl
      simp [List.getD, hmap]
    rw [hmc_eq]
    have hargs_split : interpList σ args ρ γ = nr ++ rs := by
      rw [← hnr_eq, ← hrs_eq, List.take_append_drop]
    have hdrop : (args.drop cdecl.nonRec.length).toList.map (fun t => interp σ (.dataElim d ps P ms t) ρ γ) =
        rs.map (dataElimVal (ds.specOf (interpList σ ps ρ γ)) (interpList σ ms ρ γ)) := by
      rw [toList_drop]
      have hstep : ∀ xs : List Tm,
          (xs.drop cdecl.nonRec.length).map (fun t => interp σ (.dataElim d ps P ms t) ρ γ) =
          ((xs.map (fun t => interp σ t ρ γ)).drop cdecl.nonRec.length).map
            (dataElimVal (ds.specOf (interpList σ ps ρ γ)) (interpList σ ms ρ γ)) := by
        intro xs
        simp only [List.map_drop, List.map_map]
        congr 2; funext t; simp only [Function.comp, interp, hσd]
      rw [hstep, ← interpList_eq_toList_map, hrs_eq]
    rw [hargs_split, hdrop, List.append_assoc]

/-! ## Mutual structural soundness for F1 -/

set_option maxHeartbeats 800000 in
mutual

theorem sound_wf {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx}
    (h : Wf S Ψ Φ Γ) : SemWf S Φ Γ :=
  match h with
  | .nil _ => trivial
  | .cons hA => by
    have ih := sound_ty hU hA
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm
    exact ⟨TyCode_of_mem_univC hl hm, fun σ' ρ' γ' href => (hinv σ' ρ' γ' href).1⟩

theorem sound_ty {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx} {t A : Tm}
    (h : HasTy S Ψ Φ Γ t A) : SemTy S Φ Γ t A :=
  match h with
  | .var hwf hl => by
    have ih := sound_wf hU hwf
    refine ⟨ih, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    exact semWf_lookup ih hσ hρ hΦ hγ hl
  | .conv ht hAB => by
    have iht := sound_ty hU ht
    have ihAB := sound_eq hU hAB
    refine ⟨iht.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, htm, htinv⟩ := iht.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hU', _, hBm, hEq, hABinv⟩ := ihAB.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hBm
    refine ⟨TyCode_of_mem_univC hl hBm, hEq ▸ htm, fun σ' ρ' γ' href =>
      ⟨(htinv σ' ρ' γ' href).1, (hABinv σ' ρ' γ' href).2.1⟩⟩
  | .restrict _ hent ht => by
    have ih := sound_ty hU ht
    refine ⟨semWf_restrict hent ih.1, fun σ ρ γ hσ hρ hΦ' hγ =>
      ih.2 σ ρ γ hσ hρ (entails_iff.1 hent ρ hρ hΦ') hγ⟩
  | .wk (Γ := Γ) (B := B) ht hB => by
    have iht := sound_ty hU ht
    have ihB := sound_ty hU hB
    have hwf : SemWf S Φ (B :: Γ) := by
      refine ⟨ihB.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
      obtain ⟨hU', hBm, hBinv⟩ := ihB.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
      rw [hUe] at hBm
      exact ⟨TyCode_of_mem_univC hl hBm, fun σ' ρ' γ' href => (hBinv σ' ρ' γ' href).1⟩
    refine ⟨hwf, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, htm, hinv⟩ := iht.2 σ ρ (fun n => γ (n + 1)) hσ hρ hΦ hγ.1
    have hsh : ∀ σ' ρ' γ' (u : Tm), interp σ' u.shift ρ' γ' = interp σ' u ρ' (fun n => γ' (n + 1)) :=
      fun σ' ρ' γ' u => interp_ren σ' u Nat.succ id ρ' γ'
    rw [hsh σ ρ γ, hsh σ ρ γ]
    refine ⟨hA, htm, fun σ' ρ' γ' href => ?_⟩
    rw [hsh σ' ρ' γ', hsh σ' ρ' γ']
    exact hinv σ' ρ' (fun n => γ' (n + 1)) ⟨href.1, href.2.1, href.2.2.1, href.2.2.2.2⟩
  | .dwk (Φ := Φ) (Γ := Γ) ht => by
    have ih := sound_ty hU ht
    refine ⟨semWf_dshift ih.1, fun σ ρ γ hσ hρ hΦs hγ => ?_⟩
    have hρtail : K3Asg (fun n => ρ (n + 1)) := fun n => hρ (n + 1)
    have hρeq : extI (fun n => ρ (n + 1)) (ρ 0) = ρ := by funext n; cases n <;> rfl
    have hΦs' : Φ.eval (fun n => ρ (n + 1)) = .one := by
      rw [← eval_shift_extI Φ (fun n => ρ (n + 1)) (ρ 0), hρeq]; exact hΦs
    have hγ' : EnvOK σ (fun n => ρ (n + 1)) Γ γ := by
      rw [← envOK_dshift σ (fun n => ρ (n + 1)) (ρ 0) Γ γ, hρeq]; exact hγ
    obtain ⟨hA, htm, hinv⟩ := ih.2 σ (fun n => ρ (n + 1)) γ hσ hρtail hΦs' hγ'
    have hds : ∀ σ' ρ' γ' (u : Tm), interp σ' u.dshift ρ' γ' = interp σ' u (fun n => ρ' (n + 1)) γ' :=
      fun σ' ρ' γ' u => interp_ren σ' u id Nat.succ ρ' γ'
    rw [hds σ ρ γ, hds σ ρ γ]
    refine ⟨hA, htm, fun σ' ρ' γ' href => ?_⟩
    rw [hds σ' ρ' γ', hds σ' ρ' γ']
    exact hinv σ' (fun n => ρ' (n + 1)) γ'
      ⟨href.1, href.2.1, ⟨hρtail, fun n => href.2.2.1.2.1 (n + 1), fun n => href.2.2.1.2.2 (n + 1)⟩,
        (envEq_dshift Γ γ γ').1 href.2.2.2⟩
  | .inst (a := a) ht ha => by
    have iht := sound_ty hU ht
    have iha := sound_ty hU ha
    refine ⟨iha.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hB, htm, htinv⟩ := iht.2 σ ρ (extE γ (interp σ a ρ γ)) hσ hρ hΦ ⟨hγ, ham⟩
    rw [interp_inst, interp_inst]
    refine ⟨hB, htm, fun σ' ρ' γ' href => ?_⟩
    have hae := (hainv σ' ρ' γ' href).1
    rw [interp_inst, interp_inst, ← hae]
    exact htinv σ' ρ' (extE γ' (interp σ a ρ γ)) (stateRef_extE href)
  | .dinst (Φ := Φ) (Γ := Γ) (r := r) ht _ => by
    have ih := sound_ty hU ht
    refine ⟨semWf_of_dshift ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hkr := eval_k3 hρ r
    have hΦ' : Φ.shift.eval (extI ρ (r.eval ρ)) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγ' : EnvOK σ (extI ρ (r.eval ρ)) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨hA, htm, hinv⟩ := ih.2 σ (extI ρ (r.eval ρ)) γ hσ (k3Asg_extI hρ hkr) hΦ' hγ'
    rw [interp_dinst, interp_dinst]
    refine ⟨hA, htm, fun σ' ρ' γ' href => ?_⟩
    rw [interp_dinst, interp_dinst]
    exact hinv σ' (extI ρ' (r.eval ρ')) γ' (stateRef_extI href hkr (eval_k3 href.2.2.1.2.1 r) (href.2.2.1.eval r))
  | .ctxConv (Γ := Γ) (B := B) ht hAB => by
    have iht := sound_ty hU ht
    have ihAB := sound_eq hU hAB
    have hwf : SemWf S Φ (B :: Γ) := by
      refine ⟨ihAB.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
      obtain ⟨hU', _, hBm, _, hABinv⟩ := ihAB.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
      rw [hUe] at hBm
      exact ⟨TyCode_of_mem_univC hl hBm, fun σ' ρ' γ' href => (hABinv σ' ρ' γ' href).2.1⟩
    refine ⟨hwf, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, _, hEq, _⟩ := ihAB.2 σ ρ (fun n => γ (n + 1)) hσ hρ hΦ hγ.1
    exact iht.2 σ ρ γ hσ hρ hΦ ⟨hγ.1, hEq.symm ▸ hγ.2⟩
  | .eqL he => by
    have ih := sound_eq hU he
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, ht, _, _, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨hA, ht, fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).2.2⟩⟩
  | .eqR he => by
    have ih := sound_eq hU he
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, _, hu, _, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨hA, hu, fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).2.1, (hinv σ' ρ' γ' href).2.2⟩⟩
  | .constTy hk hwf => by
    have ihwf := sound_wf hU hwf
    obtain ⟨hlvl, hsem, hinv⟩ := hU _ _ hk
    refine ⟨ihwf, fun σ ρ γ hσ hρ _ _ => ?_⟩
    obtain ⟨hty, _, _⟩ := hsem σ ρ γ hσ hρ
    refine ⟨by simp only [interp, if_pos hlvl]; exact TyCode_of_WF (succ_le_five hlvl) (WF_univ (Nat.lt_succ_self _)),
      by simp only [interp, if_pos hlvl]; exact hty, fun σ' ρ' γ' href => ?_⟩
    have hst : StateRef S [] σ ρ γ σ' ρ' γ' := ⟨href.1, href.2.1, href.2.2.1, trivial⟩
    exact ⟨(hinv σ ρ γ σ' ρ' γ' hst).1, rfl⟩
  | .const hk hwf => by
    have ihwf := sound_wf hU hwf
    obtain ⟨hlvl, hsem, hinv⟩ := hU _ _ hk
    refine ⟨ihwf, fun σ ρ γ hσ hρ _ _ => ?_⟩
    obtain ⟨hty, hbody, hσk⟩ := hsem σ ρ γ hσ hρ
    refine ⟨TyCode_of_mem_univC hlvl hty, by simp only [interp, hσk]; exact hbody,
      fun σ' ρ' γ' href => ?_⟩
    have hst : StateRef S [] σ ρ γ σ' ρ' γ' := ⟨href.1, href.2.1, href.2.2.1, trivial⟩
    obtain ⟨_, _, hσk'⟩ := hsem σ' ρ' γ' href.2.1 href.2.2.1.2.1
    obtain ⟨htyEq, hbodyEq⟩ := hinv σ ρ γ σ' ρ' γ' hst
    exact ⟨by simp only [interp, hσk, hσk']; exact hbodyEq, htyEq⟩
  | .univ (l := l) hl hwf => by
    have ih := sound_wf hU hwf
    refine ⟨ih, fun _ _ _ _ _ _ _ => ?_⟩
    have hl' : l ≤ maxLevel := Nat.le_of_succ_le hl
    refine ⟨by simp only [interp, if_pos hl]; exact TyCode_of_WF (succ_le_five hl) (WF_univ (Nat.lt_succ_self _)),
      by simp only [interp, if_pos hl, if_pos hl']; exact univC_mem_univC hl,
      fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | .cumul hl hA => by
    have ih := sound_ty hU hA
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm
    refine ⟨by simp only [interp, if_pos hl]; exact TyCode_of_WF (succ_le_five hl) (WF_univ (Nat.lt_succ_self _)),
      by simp only [interp, if_pos hl]; exact cumul_univC hl hAm,
      fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).1, rfl⟩⟩
  | .pi (A := A) (B := B) (l := l) hA hB => by
    have ihA := sound_ty hU hA
    have ihB := sound_ty hU hB
    refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm
    have hATy : TyCode (interp σ A ρ γ) := TyCode_of_mem_univC hl hAm
    have hBwf : ∀ x ∈ El (interp σ A ρ γ), WF l (interp σ B ρ (extE γ x)) := fun x hx => by
      obtain ⟨_, hBm, _⟩ := ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩
      simp only [interp, if_pos hl] at hBm; exact WF_of_mem_univC hBm
    refine ⟨hU', by simp only [interp, if_pos hATy, if_pos hl]; exact WF_mem_univC hl (WF_pi (WF_of_mem_univC hAm) hBwf),
      fun σ' ρ' γ' href => ?_⟩
    have hAe := (hAinv σ' ρ' γ' href).1
    have hATy' : TyCode (interp σ' A ρ' γ') := hAe ▸ hATy
    refine ⟨?_, (hAinv σ' ρ' γ' href).2⟩
    simp only [interp, if_pos hATy, if_pos hATy']
    rw [← hAe]
    exact piC_congr fun x hx => (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.1
  | .piDom hP => by
    have ih := sound_ty hU hP
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hPm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hPm
    have hwf := WF_of_mem_univC hPm
    obtain ⟨_, hpi⟩ := interp_pi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    refine ⟨hU', by rw [hUe]; exact WF_mem_univC hl (WF_pi_inv (hpi ▸ hwf)).1,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpiEq, hUe'⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hpi'⟩ := interp_pi_inv (hpiEq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    exact ⟨(piC_inj (hpi.symm.trans (hpiEq.trans hpi'))).1, hUe'⟩
  | .piCod (Γ := Γ) (A := A) hP => by
    have ih := sound_ty hU hP
    have hwfDom : SemWf S Φ (A :: Γ) := by
      refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
      obtain ⟨hU', hPm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
      rw [hUe] at hPm
      have hwf := WF_of_mem_univC hPm
      obtain ⟨hATy, hpi⟩ := interp_pi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
      refine ⟨hATy, fun σ' ρ' γ' href => ?_⟩
      have hpiEq := (hinv σ' ρ' γ' href).1
      obtain ⟨_, hpi'⟩ := interp_pi_inv (hpiEq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
      exact (piC_inj (hpi.symm.trans (hpiEq.trans hpi'))).1
    refine ⟨hwfDom, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hPm, hinv⟩ := ih.2 σ ρ (fun n => γ (n + 1)) hσ hρ hΦ hγ.1
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hPm
    have hwf := WF_of_mem_univC hPm
    obtain ⟨_, hpi⟩ := interp_pi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hγeq : extE (fun n => γ (n + 1)) (γ 0) = γ := by funext n; cases n <;> rfl
    have hBwf := (WF_pi_inv (hpi ▸ hwf)).2 (γ 0) hγ.2
    rw [hγeq] at hBwf
    refine ⟨hU', by simp only [interp, if_pos hl]; exact WF_mem_univC hl hBwf, fun σ' ρ' γ' href => ?_⟩
    have htail : StateRef S Γ σ ρ (fun n => γ (n + 1)) σ' ρ' (fun n => γ' (n + 1)) :=
      ⟨href.1, href.2.1, href.2.2.1, href.2.2.2.2⟩
    obtain ⟨hpiEq, hUe'⟩ := hinv σ' ρ' (fun n => γ' (n + 1)) htail
    obtain ⟨_, hpi'⟩ := interp_pi_inv (hpiEq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hBe := (piC_inj (hpi.symm.trans (hpiEq.trans hpi'))).2 (γ 0) hγ.2
    have hγ'eq : extE (fun n => γ' (n + 1)) (γ 0) = γ' := by
      funext n; cases n with
      | zero => exact href.2.2.2.1
      | succ _ => rfl
    rw [hγeq, hγ'eq] at hBe
    exact ⟨hBe, hUe'⟩
  | .lam hP ht => by
    have ihP := sound_ty hU hP
    have iht := sound_ty hU ht
    refine ⟨ihP.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hPm, hPinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hPm
    have hPTy := TyCode_of_mem_univC hl hPm
    obtain ⟨hATy, hpi⟩ := interp_pi_inv (TyCode_ne_empty hPTy)
    refine ⟨hPTy, ?_, fun σ' ρ' γ' href => ?_⟩
    · rw [hpi, mem_El_piC]
      refine ⟨fun x => interp σ _ ρ (extE γ x),
        fun x hx => (iht.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.1, by simp only [interp, if_pos hATy]⟩
    · obtain ⟨hPeq, _⟩ := hPinv σ' ρ' γ' href
      obtain ⟨hATy', hpi'⟩ := interp_pi_inv (hPeq ▸ TyCode_ne_empty hPTy)
      have hAe := (piC_inj (hpi.symm.trans (hPeq.trans hpi'))).1
      refine ⟨?_, hPeq⟩
      simp only [interp, if_pos hATy, if_pos hATy']
      rw [← hAe]
      exact lamVal_congr fun x hx =>
        (iht.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.1
  | .app hf ha => by
    have ihf := sound_ty hU hf
    have iha := sound_ty hU ha
    refine ⟨ihf.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hfm, hfinv⟩ := ihf.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hpi⟩ := interp_pi_inv (TyCode_ne_empty hPTy)
    have hBWF := (WF_pi_inv (hpi ▸ hPTy)).2
    rw [hpi, mem_El_piC] at hfm
    obtain ⟨fv, hfv, hfeq⟩ := hfm
    rw [interp_inst]
    refine ⟨hBWF _ ham, by simp only [interp, hfeq, appVal_lamVal ham]; exact hfv _ ham,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hfeq', hPeq⟩ := hfinv σ' ρ' γ' href
    obtain ⟨haeq', _⟩ := hainv σ' ρ' γ' href
    obtain ⟨_, hpi'⟩ := interp_pi_inv (hPeq ▸ TyCode_ne_empty hPTy)
    have hBe := (piC_inj (hpi.symm.trans (hPeq.trans hpi'))).2 _ ham
    rw [interp_inst, ← haeq']
    exact ⟨by simp only [interp, hfeq', haeq'], hBe⟩
  | .sigma (A := A) (B := B) (l := l) hA hB => by
    have ihA := sound_ty hU hA
    have ihB := sound_ty hU hB
    refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm
    have hATy := TyCode_of_mem_univC hl hAm
    have hBwf : ∀ x ∈ El (interp σ A ρ γ), WF l (interp σ B ρ (extE γ x)) := fun x hx => by
      obtain ⟨_, hBm, _⟩ := ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩
      simp only [interp, if_pos hl] at hBm; exact WF_of_mem_univC hBm
    refine ⟨hU', by simp only [interp, if_pos hATy, if_pos hl]; exact WF_mem_univC hl (WF_sigma (WF_of_mem_univC hAm) hBwf),
      fun σ' ρ' γ' href => ?_⟩
    have hAe := (hAinv σ' ρ' γ' href).1
    have hATy' : TyCode (interp σ' A ρ' γ') := hAe ▸ hATy
    refine ⟨?_, (hAinv σ' ρ' γ' href).2⟩
    simp only [interp, if_pos hATy, if_pos hATy']
    rw [← hAe]
    exact sigmaC_congr fun x hx =>
      (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.1
  | .sigmaDom hS => by
    have ih := sound_ty hU hS
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hSm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hSm
    have hwf := WF_of_mem_univC hSm
    obtain ⟨_, hsg⟩ := interp_sigma_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    refine ⟨hU', by rw [hUe]; exact WF_mem_univC hl (WF_sigma_inv (hsg ▸ hwf)).1,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hsgEq, hUe'⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hsg'⟩ := interp_sigma_inv (hsgEq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    exact ⟨(sigmaC_inj (hsg.symm.trans (hsgEq.trans hsg'))).1, hUe'⟩
  | .sigmaCod (Γ := Γ) (A := A) hS => by
    have ih := sound_ty hU hS
    have hwfDom : SemWf S Φ (A :: Γ) := by
      refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
      obtain ⟨hU', hSm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
      rw [hUe] at hSm
      have hwf := WF_of_mem_univC hSm
      obtain ⟨hATy, hsg⟩ := interp_sigma_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
      refine ⟨hATy, fun σ' ρ' γ' href => ?_⟩
      have hsgEq := (hinv σ' ρ' γ' href).1
      obtain ⟨_, hsg'⟩ := interp_sigma_inv (hsgEq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
      exact (sigmaC_inj (hsg.symm.trans (hsgEq.trans hsg'))).1
    refine ⟨hwfDom, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hSm, hinv⟩ := ih.2 σ ρ (fun n => γ (n + 1)) hσ hρ hΦ hγ.1
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hSm
    have hwf := WF_of_mem_univC hSm
    obtain ⟨_, hsg⟩ := interp_sigma_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hγeq : extE (fun n => γ (n + 1)) (γ 0) = γ := by funext n; cases n <;> rfl
    have hBwf := (WF_sigma_inv (hsg ▸ hwf)).2 (γ 0) hγ.2
    rw [hγeq] at hBwf
    refine ⟨hU', by simp only [interp, if_pos hl]; exact WF_mem_univC hl hBwf, fun σ' ρ' γ' href => ?_⟩
    have htail : StateRef S Γ σ ρ (fun n => γ (n + 1)) σ' ρ' (fun n => γ' (n + 1)) :=
      ⟨href.1, href.2.1, href.2.2.1, href.2.2.2.2⟩
    obtain ⟨hsgEq, hUe'⟩ := hinv σ' ρ' (fun n => γ' (n + 1)) htail
    obtain ⟨_, hsg'⟩ := interp_sigma_inv (hsgEq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hBe := (sigmaC_inj (hsg.symm.trans (hsgEq.trans hsg'))).2 (γ 0) hγ.2
    have hγ'eq : extE (fun n => γ' (n + 1)) (γ 0) = γ' := by
      funext n; cases n with
      | zero => exact href.2.2.2.1
      | succ _ => rfl
    rw [hγeq, hγ'eq] at hBe
    exact ⟨hBe, hUe'⟩
  | .pair hS ha hb => by
    have ihS := sound_ty hU hS
    have iha := sound_ty hU ha
    have ihb := sound_ty hU hb
    refine ⟨ihS.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hSm, hSinv⟩ := ihS.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hSm
    have hSTy := TyCode_of_mem_univC hl hSm
    obtain ⟨_, hsg⟩ := interp_sigma_inv (TyCode_ne_empty hSTy)
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hbm, hbinv⟩ := ihb.2 σ ρ γ hσ hρ hΦ hγ
    rw [interp_inst] at hbm
    refine ⟨hSTy, by rw [hsg, mem_El_sigmaC]; exact ⟨_, ham, _, hbm, rfl⟩,
      fun σ' ρ' γ' href => ⟨by simp only [interp, (hainv σ' ρ' γ' href).1, (hbinv σ' ρ' γ' href).1],
        (hSinv σ' ρ' γ' href).1⟩⟩
  | .fst hp => by
    have ih := sound_ty hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hSTy, hpm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hATy, hsg⟩ := interp_sigma_inv (TyCode_ne_empty hSTy)
    rw [hsg, mem_El_sigmaC] at hpm
    obtain ⟨x, hx, _, _, hpeq⟩ := hpm
    refine ⟨hATy, by simp only [interp, hpeq, fstVal_pairVal]; exact hx, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpeq', hSeq⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hsg'⟩ := interp_sigma_inv (hSeq ▸ TyCode_ne_empty hSTy)
    exact ⟨by simp only [interp, hpeq'], (sigmaC_inj (hsg.symm.trans (hSeq.trans hsg'))).1⟩
  | .snd (p := p) hp => by
    have ih := sound_ty hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hSTy, hpm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hsg⟩ := interp_sigma_inv (TyCode_ne_empty hSTy)
    have hBWF := (WF_sigma_inv (hsg ▸ hSTy)).2
    rw [hsg, mem_El_sigmaC] at hpm
    obtain ⟨x, hx, y, hy, hpeq⟩ := hpm
    have hfst : interp σ (.fst p) ρ γ = x := by simp only [interp, hpeq, fstVal_pairVal]
    rw [interp_inst, hfst]
    refine ⟨hBWF x hx, by simp only [interp, hpeq, sndVal_pairVal]; exact hy, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpeq', hSeq⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hsg'⟩ := interp_sigma_inv (hSeq ▸ TyCode_ne_empty hSTy)
    have hfst' : interp σ' (.fst p) ρ' γ' = x := by simp only [interp, ← hpeq', hpeq, fstVal_pairVal]
    rw [interp_inst, hfst']
    exact ⟨by simp only [interp, hpeq'], (sigmaC_inj (hsg.symm.trans (hSeq.trans hsg'))).2 x hx⟩
  | .path (Φ := Φ) (Γ := Γ) (A := A) hA ha hb => by
    have ihA := sound_ty hU hA
    have iha := sound_ty hU ha
    have ihb := sound_ty hU hb
    refine ⟨iha.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨hU', hAma, hAinv⟩ := ihA.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAma
    have hATya := TyCode_of_mem_univC hl hAma
    have hA0 : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have hA1 : interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hbm, hbinv⟩ := ihb.2 σ ρ γ hσ hρ hΦ hγ
    rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0] at ham
    rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1] at hbm
    have hcond : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ ∧
        interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ ∧ TyCode (interp σ A (extI ρ .a) γ) :=
      ⟨hA0, hA1, hATya⟩
    refine ⟨hU', ?_, fun σ' ρ' γ' href => ?_⟩
    · simp only [interp, if_pos hcond, if_pos hl]
      exact WF_mem_univC hl (WF_path (WF_of_mem_univC hAma) ham hbm)
    · have hAa' := (hAinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))).1
      have hA0' : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' :=
        (hAinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa'
      have hA1' : interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' :=
        (hAinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa'
      have hcond' : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' ∧
          interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' ∧ TyCode (interp σ' A (extI ρ' .a) γ') :=
        ⟨hA0', hA1', hAa' ▸ hATya⟩
      refine ⟨?_, rfl⟩
      dsimp only [interp]; rw [if_pos hcond, if_pos hcond', hAa', (hainv σ' ρ' γ' href).1, (hbinv σ' ρ' γ' href).1]
  | .pathLine (Φ := Φ) (Γ := Γ) (A := A) hP => by
    have ih := sound_ty hU hP
    refine ⟨semWf_dshift ih.1, fun σ ρ γ hσ hρ hΦs hγ => ?_⟩
    have hρtail : K3Asg (fun n => ρ (n + 1)) := fun n => hρ (n + 1)
    have hρeq : extI (fun n => ρ (n + 1)) (ρ 0) = ρ := by funext n; cases n <;> rfl
    have hΦs' : Φ.eval (fun n => ρ (n + 1)) = .one := by
      rw [← eval_shift_extI Φ (fun n => ρ (n + 1)) (ρ 0), hρeq]; exact hΦs
    have hγ' : EnvOK σ (fun n => ρ (n + 1)) Γ γ := by
      rw [← envOK_dshift σ (fun n => ρ (n + 1)) (ρ 0) Γ γ, hρeq]; exact hγ
    obtain ⟨hU', hPm, hinv⟩ := ih.2 σ (fun n => ρ (n + 1)) γ hσ hρtail hΦs' hγ'
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hPm
    have hwf := WF_of_mem_univC hPm
    obtain ⟨hA0, hA1, _, hpe⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hAeq : interp σ A ρ γ = interp σ A (extI (fun n => ρ (n + 1)) .a) γ := by
      rw [← hρeq]; exact const_line_at (hρ 0) hA0 hA1
    refine ⟨hU', by simp only [interp, if_pos hl]; rw [hAeq]; exact WF_mem_univC hl (WF_path_inv (hpe ▸ hwf)).1,
      fun σ' ρ' γ' href => ?_⟩
    have htail : StateRef S Γ σ (fun n => ρ (n + 1)) γ σ' (fun n => ρ' (n + 1)) γ' :=
      ⟨href.1, href.2.1, ⟨hρtail, fun n => href.2.2.1.2.1 (n + 1), fun n => href.2.2.1.2.2 (n + 1)⟩,
        (envEq_dshift Γ γ γ').1 href.2.2.2⟩
    obtain ⟨hPeq, hUe'⟩ := hinv σ' (fun n => ρ' (n + 1)) γ' htail
    obtain ⟨hA0', hA1', _, hpe'⟩ := interp_path_inv (hPeq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hρ'eq : extI (fun n => ρ' (n + 1)) (ρ' 0) = ρ' := by funext n; cases n <;> rfl
    have hAeq' : interp σ' A ρ' γ' = interp σ' A (extI (fun n => ρ' (n + 1)) .a) γ' := by
      rw [← hρ'eq]; exact const_line_at (href.2.2.1.2.1 0) hA0' hA1'
    exact ⟨by rw [hAeq, hAeq']; exact (pathC_inj (hpe.symm.trans (hPeq.trans hpe'))).1, hUe'⟩
  | .pathLeft (A := A) hP => by
    have ih := sound_ty hU hP
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hPm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hPm
    have hwf := WF_of_mem_univC hPm
    obtain ⟨hA0, _, hATy, hpe⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hAd0 : interp σ (A.dinst .zero) ρ γ = interp σ A (extI ρ .a) γ := by
      rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0]
    refine ⟨hAd0.symm ▸ hATy, by rw [hAd0]; exact (WF_path_inv (hpe ▸ hwf)).2.1,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hPeq, _⟩ := hinv σ' ρ' γ' href
    obtain ⟨hA0', _, _, hpe'⟩ := interp_path_inv (hPeq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    obtain ⟨hAi, hai, _⟩ := pathC_inj (hpe.symm.trans (hPeq.trans hpe'))
    have hAd0' : interp σ' (A.dinst .zero) ρ' γ' = interp σ' A (extI ρ' .a) γ' := by
      rw [interp_dinst, show I.zero.eval ρ' = .zero from rfl, hA0']
    exact ⟨hai, by rw [hAd0, hAd0', hAi]⟩
  | .pathRight (A := A) hP => by
    have ih := sound_ty hU hP
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hPm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hPm
    have hwf := WF_of_mem_univC hPm
    obtain ⟨_, hA1, hATy, hpe⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hAd1 : interp σ (A.dinst .one) ρ γ = interp σ A (extI ρ .a) γ := by
      rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
    refine ⟨hAd1.symm ▸ hATy, by rw [hAd1]; exact (WF_path_inv (hpe ▸ hwf)).2.2,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hPeq, _⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hA1', _, hpe'⟩ := interp_path_inv (hPeq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    obtain ⟨hAi, _, hbi⟩ := pathC_inj (hpe.symm.trans (hPeq.trans hpe'))
    have hAd1' : interp σ' (A.dinst .one) ρ' γ' = interp σ' A (extI ρ' .a) γ' := by
      rw [interp_dinst, show I.one.eval ρ' = .one from rfl, hA1']
    exact ⟨hbi, by rw [hAd1, hAd1', hAi]⟩
  | .plam (Φ := Φ) (Γ := Γ) (a := a) (b := b) (t := t) hP ht he0 he1 => by
    have ihP := sound_ty hU hP
    have iht := sound_ty hU ht
    have ihe0 := sound_eq hU he0
    have ihe1 := sound_eq hU he1
    refine ⟨ihP.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hPm, hPinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hPm
    have hPTy := TyCode_of_mem_univC hl hPm
    obtain ⟨_, _, _, hpe⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨_, hta, htinv⟩ := iht.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    have ht0 : interp σ t (extI ρ .zero) γ = interp σ t (extI ρ .a) γ :=
      (htinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have ht1 : interp σ t (extI ρ .one) γ = interp σ t (extI ρ .a) γ :=
      (htinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have h0eq : interp σ t (extI ρ .a) γ = interp σ a ρ γ := by
      have := (ihe0.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1
      rwa [interp_dinst, show I.zero.eval ρ = .zero from rfl, ht0] at this
    have h1eq : interp σ t (extI ρ .a) γ = interp σ b ρ γ := by
      have := (ihe1.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1
      rwa [interp_dinst, show I.one.eval ρ = .one from rfl, ht1] at this
    refine ⟨hPTy, by rw [hpe, mem_El_pathC, interp_plam_of ht0 ht1]; exact ⟨hta, h0eq, h1eq⟩,
      fun σ' ρ' γ' href => ?_⟩
    have hta' := (htinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))).1
    have ht0' : interp σ' t (extI ρ' .zero) γ' = interp σ' t (extI ρ' .a) γ' :=
      (htinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hta'
    have ht1' : interp σ' t (extI ρ' .one) γ' = interp σ' t (extI ρ' .a) γ' :=
      (htinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hta'
    rw [interp_plam_of ht0 ht1, interp_plam_of ht0' ht1']
    exact ⟨hta', (hPinv σ' ρ' γ' href).1⟩
  | .papp (r := r) hp _ => by
    have ih := sound_ty hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hpm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hA0, hA1, hATy, hpe⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    rw [hpe, mem_El_pathC] at hpm
    have hAr := const_line_dinst (r := r) hρ hA0 hA1
    refine ⟨hAr.symm ▸ hATy, by simp only [interp, hAr]; exact hpm.1, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpeq, hPeq⟩ := hinv σ' ρ' γ' href
    obtain ⟨hA0', hA1', _, hpe'⟩ := interp_path_inv (hPeq ▸ TyCode_ne_empty hPTy)
    have hAr' := const_line_dinst (r := r) href.2.2.1.2.1 hA0' hA1'
    exact ⟨hpeq, by rw [hAr, hAr']; exact (pathC_inj (hpe.symm.trans (hPeq.trans hpe'))).1⟩
  | .ipi (Φ := Φ) (Γ := Γ) (A := A) hwf hA => by
    have ihwf := sound_wf hU hwf
    have ihA := sound_ty hU hA
    refine ⟨ihwf, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨hU', hAma, hAinv⟩ := ihA.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAma
    have hATya := TyCode_of_mem_univC hl hAma
    have hA0 : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have hA1 : interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have hcond : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ ∧
        interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ ∧ TyCode (interp σ A (extI ρ .a) γ) :=
      ⟨hA0, hA1, hATya⟩
    refine ⟨hU', by simp only [interp, if_pos hcond, if_pos hl]; exact WF_mem_univC hl (WF_ipi (WF_of_mem_univC hAma)),
      fun σ' ρ' γ' href => ?_⟩
    have hAa' := (hAinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))).1
    have hA0' : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa'
    have hA1' : interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa'
    have hcond' : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' ∧
        interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' ∧ TyCode (interp σ' A (extI ρ' .a) γ') :=
      ⟨hA0', hA1', hAa' ▸ hATya⟩
    refine ⟨?_, rfl⟩
    dsimp only [interp]; rw [if_pos hcond, if_pos hcond', hAa']
  | .ipiBody (Φ := Φ) (Γ := Γ) (A := A) hI => by
    have ih := sound_ty hU hI
    refine ⟨semWf_dshift ih.1, fun σ ρ γ hσ hρ hΦs hγ => ?_⟩
    have hρtail : K3Asg (fun n => ρ (n + 1)) := fun n => hρ (n + 1)
    have hρeq : extI (fun n => ρ (n + 1)) (ρ 0) = ρ := by funext n; cases n <;> rfl
    have hΦs' : Φ.eval (fun n => ρ (n + 1)) = .one := by
      rw [← eval_shift_extI Φ (fun n => ρ (n + 1)) (ρ 0), hρeq]; exact hΦs
    have hγ' : EnvOK σ (fun n => ρ (n + 1)) Γ γ := by
      rw [← envOK_dshift σ (fun n => ρ (n + 1)) (ρ 0) Γ γ, hρeq]; exact hγ
    obtain ⟨hU', hIm, hinv⟩ := ih.2 σ (fun n => ρ (n + 1)) γ hσ hρtail hΦs' hγ'
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hIm
    have hwf := WF_of_mem_univC hIm
    obtain ⟨hA0, hA1, _, hie⟩ := interp_ipi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hAeq : interp σ A ρ γ = interp σ A (extI (fun n => ρ (n + 1)) .a) γ := by
      rw [← hρeq]; exact const_line_at (hρ 0) hA0 hA1
    refine ⟨hU', by simp only [interp, if_pos hl]; rw [hAeq]; exact WF_mem_univC hl (WF_ipi_inv (hie ▸ hwf)),
      fun σ' ρ' γ' href => ?_⟩
    have htail : StateRef S Γ σ (fun n => ρ (n + 1)) γ σ' (fun n => ρ' (n + 1)) γ' :=
      ⟨href.1, href.2.1, ⟨hρtail, fun n => href.2.2.1.2.1 (n + 1), fun n => href.2.2.1.2.2 (n + 1)⟩,
        (envEq_dshift Γ γ γ').1 href.2.2.2⟩
    obtain ⟨hIeq, hUe'⟩ := hinv σ' (fun n => ρ' (n + 1)) γ' htail
    obtain ⟨hA0', hA1', _, hie'⟩ := interp_ipi_inv (hIeq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    have hρ'eq : extI (fun n => ρ' (n + 1)) (ρ' 0) = ρ' := by funext n; cases n <;> rfl
    have hAeq' : interp σ' A ρ' γ' = interp σ' A (extI (fun n => ρ' (n + 1)) .a) γ' := by
      rw [← hρ'eq]; exact const_line_at (href.2.2.1.2.1 0) hA0' hA1'
    exact ⟨by rw [hAeq, hAeq']; exact ipiC_inj (hie.symm.trans (hIeq.trans hie')), hUe'⟩
  | .ilam (Φ := Φ) (Γ := Γ) (t := t) hI ht => by
    have ihI := sound_ty hU hI
    have iht := sound_ty hU ht
    refine ⟨ihI.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hIm, hIinv⟩ := ihI.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hIm
    have hITy := TyCode_of_mem_univC hl hIm
    obtain ⟨_, _, _, hie⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨_, hta, htinv⟩ := iht.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    have ht0 : interp σ t (extI ρ .zero) γ = interp σ t (extI ρ .a) γ :=
      (htinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have ht1 : interp σ t (extI ρ .one) γ = interp σ t (extI ρ .a) γ :=
      (htinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    refine ⟨hITy, by rw [hie, El_ipiC, interp_plam_of ht0 ht1]; exact hta, fun σ' ρ' γ' href => ?_⟩
    have hta' := (htinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))).1
    have ht0' : interp σ' t (extI ρ' .zero) γ' = interp σ' t (extI ρ' .a) γ' :=
      (htinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hta'
    have ht1' : interp σ' t (extI ρ' .one) γ' = interp σ' t (extI ρ' .a) γ' :=
      (htinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hta'
    rw [interp_plam_of ht0 ht1, interp_plam_of ht0' ht1']
    exact ⟨hta', (hIinv σ' ρ' γ' href).1⟩
  | .iapp (r := r) hp _ => by
    have ih := sound_ty hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hITy, hpm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hA0, hA1, hATy, hie⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
    rw [hie, El_ipiC] at hpm
    have hAr := const_line_dinst (r := r) hρ hA0 hA1
    refine ⟨hAr.symm ▸ hATy, by simp only [interp, hAr]; exact hpm, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpeq, hIeq⟩ := hinv σ' ρ' γ' href
    obtain ⟨hA0', hA1', _, hie'⟩ := interp_ipi_inv (hIeq ▸ TyCode_ne_empty hITy)
    have hAr' := const_line_dinst (r := r) href.2.2.1.2.1 hA0' hA1'
    exact ⟨hpeq, by rw [hAr, hAr']; exact ipiC_inj (hie.symm.trans (hIeq.trans hie'))⟩
  | .split (Φ := Φ) (φ := φ) (ψ := ψ) (t := t) (u := u) _ _ hor hA ht hu htu => by
    have ihA := sound_ty hU hA
    have iht := sound_ty hU ht
    have ihu := sound_ty hU hu
    have ihtu := sound_eq hU htu
    refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm
    have hATy := TyCode_of_mem_univC hl hAm
    have hor1 : φ.eval ρ = .one ∨ ψ.eval ρ = .one :=
      (join_one_iff_k3 (eval_k3 hρ φ) (eval_k3 hρ ψ)).1 (entails_iff.1 hor ρ hρ hΦ)
    refine ⟨hATy, ?_, fun σ' ρ' γ' href => ?_⟩
    · rcases hor1 with hφ1 | hψ1
      · obtain ⟨_, htm, _⟩ := iht.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hφ1⟩) hγ
        have hsp : interp σ (.split φ t ψ u) ρ γ = interp σ t ρ γ :=
          interp_split_of (.inl hφ1) (fun _ => rfl) fun hψ1 =>
            (ihtu.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨eval_cof_one.2 ⟨hΦ, hφ1⟩, hψ1⟩) hγ).2.2.2.1.symm
        rw [hsp]; exact htm
      · obtain ⟨_, hum, _⟩ := ihu.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hψ1⟩) hγ
        have hsp : interp σ (.split φ t ψ u) ρ γ = interp σ u ρ γ :=
          interp_split_of (.inr hψ1) (fun hφ1 =>
            (ihtu.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨eval_cof_one.2 ⟨hΦ, hφ1⟩, hψ1⟩) hγ).2.2.2.1)
            (fun _ => rfl)
        rw [hsp]; exact hum
    · have hΦ' := href.2.2.1.eval_one hΦ
      have hγ' := semWf_env_stateRef ihA.1 hΦ hγ href
      rcases hor1 with hφ1 | hψ1
      · have hφ1' := href.2.2.1.eval_one hφ1
        have hteq := (iht.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hφ1⟩) hγ).2.2 σ' ρ' γ' href |>.1
        have hsp : interp σ (.split φ t ψ u) ρ γ = interp σ t ρ γ :=
          interp_split_of (.inl hφ1) (fun _ => rfl) fun hψ1 =>
            (ihtu.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨eval_cof_one.2 ⟨hΦ, hφ1⟩, hψ1⟩) hγ).2.2.2.1.symm
        have hsp' : interp σ' (.split φ t ψ u) ρ' γ' = interp σ' t ρ' γ' :=
          interp_split_of (.inl hφ1') (fun _ => rfl) fun hψ1' =>
            (ihtu.2 σ' ρ' γ' href.2.1 href.2.2.1.2.1
              (eval_cof_one.2 ⟨eval_cof_one.2 ⟨hΦ', hφ1'⟩, hψ1'⟩) hγ').2.2.2.1.symm
        exact ⟨by rw [hsp, hsp', hteq], (hAinv σ' ρ' γ' href).1⟩
      · have hψ1' := href.2.2.1.eval_one hψ1
        have hueq := (ihu.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hψ1⟩) hγ).2.2 σ' ρ' γ' href |>.1
        have hsp : interp σ (.split φ t ψ u) ρ γ = interp σ u ρ γ :=
          interp_split_of (.inr hψ1) (fun hφ1 =>
            (ihtu.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨eval_cof_one.2 ⟨hΦ, hφ1⟩, hψ1⟩) hγ).2.2.2.1)
            (fun _ => rfl)
        have hsp' : interp σ' (.split φ t ψ u) ρ' γ' = interp σ' u ρ' γ' :=
          interp_split_of (.inr hψ1') (fun hφ1' =>
            (ihtu.2 σ' ρ' γ' href.2.1 href.2.2.1.2.1
              (eval_cof_one.2 ⟨eval_cof_one.2 ⟨hΦ', hφ1'⟩, hψ1'⟩) hγ').2.2.2.1)
            (fun _ => rfl)
        exact ⟨by rw [hsp, hsp', hueq], (hAinv σ' ρ' γ' href).1⟩
  | .abort h0 hA => by
    have ihA := sound_ty hU hA
    refine ⟨ihA.1, fun _ ρ _ _ hρ hΦ _ => ?_⟩
    have h := entails_iff.1 h0 ρ hρ hΦ
    simp [I.eval] at h
  | .transp (Φ := Φ) (Γ := Γ) (A := A) (a := a) hA _ _ ha => by
    have ihA := sound_ty hU hA
    have iha := sound_ty hU ha
    refine ⟨iha.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨hU', hAma, hAinv⟩ := ihA.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAma
    have hATya := TyCode_of_mem_univC hl hAma
    have hA0 : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have hA1 : interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0] at ham
    have hAd1 : interp σ (A.dinst .one) ρ γ = interp σ A (extI ρ .a) γ := by
      rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
    refine ⟨hAd1.symm ▸ hATya, by rw [hAd1, interp_transp_of hA0 hA1 hATya ham]; exact ham,
      fun σ' ρ' γ' href => ?_⟩
    have hAa' := (hAinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))).1
    have hA0' : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa'
    have hA1' : interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa'
    have hATya' : TyCode (interp σ' A (extI ρ' .a) γ') := hAa' ▸ hATya
    have hae := (hainv σ' ρ' γ' href).1
    have ham' : interp σ' a ρ' γ' ∈ El (interp σ' A (extI ρ' .a) γ') := by rw [← hae, ← hAa']; exact ham
    have hAd1' : interp σ' (A.dinst .one) ρ' γ' = interp σ' A (extI ρ' .a) γ' := by
      rw [interp_dinst, show I.one.eval ρ' = .one from rfl, hA1']
    rw [interp_transp_of hA0 hA1 hATya ham, interp_transp_of hA0' hA1' hATya' ham', hAd1, hAd1']
    exact ⟨hae, hAa'⟩
  | .hcomp (Φ := Φ) (Γ := Γ) (φ := φ) (u := u) (a := a) hA _ hu ha hub => by
    have ihA := sound_ty hU hA
    have ihu := sound_ty hU hu
    have iha := sound_ty hU ha
    have ihub := sound_eq hU hub
    refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm
    have hATy := TyCode_of_mem_univC hl hAm
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    have htube : ∀ σ' ρ' γ', SigExtends (interpSig S) σ' S.length → K3Asg ρ' →
        Φ.eval ρ' = .one → EnvOK σ' ρ' Γ γ' → φ.eval ρ' = .one →
        interp σ' u (extI ρ' .zero) γ' = interp σ' a ρ' γ' ∧
        interp σ' u (extI ρ' .a) γ' = interp σ' a ρ' γ' ∧
        interp σ' u (extI ρ' .one) γ' = interp σ' a ρ' γ' := by
      intro σ' ρ' γ' hσ' hρ' hΦ' hγ' hφ1
      have hΦc : (cof Φ φ).shift.eval (extI ρ' .a) = .one := by
        rw [eval_shift_extI]; exact eval_cof_one.2 ⟨hΦ', hφ1⟩
      have hγ'd : EnvOK σ' (extI ρ' .a) Γ.dshift γ' := (envOK_dshift ..).2 hγ'
      obtain ⟨_, _, huinv⟩ := ihu.2 σ' (extI ρ' .a) γ' hσ' (k3Asg_extI hρ' (by decide)) hΦc hγ'd
      have hu0 : interp σ' u (extI ρ' .zero) γ' = interp σ' u (extI ρ' .a) γ' :=
        (huinv σ' (extI ρ' .zero) γ' (stateRef_extI (stateRef_refl hσ' hρ') (by decide) (by decide) (.inr rfl))).1.symm
      have hu1 : interp σ' u (extI ρ' .one) γ' = interp σ' u (extI ρ' .a) γ' :=
        (huinv σ' (extI ρ' .one) γ' (stateRef_extI (stateRef_refl hσ' hρ') (by decide) (by decide) (.inr rfl))).1.symm
      have hb := (ihub.2 σ' ρ' γ' hσ' hρ' (eval_cof_one.2 ⟨hΦ', hφ1⟩) hγ').2.2.2.1
      rw [interp_dinst, show I.zero.eval ρ' = .zero from rfl] at hb
      exact ⟨hb, hu0.symm.trans hb, hu1.trans (hu0.symm.trans hb)⟩
    have hhc := interp_hcomp_of hATy ham (htube σ ρ γ hσ hρ hΦ hγ)
    refine ⟨hATy, by rw [hhc]; exact ham, fun σ' ρ' γ' href => ?_⟩
    have hAe := (hAinv σ' ρ' γ' href).1
    have hae := (hainv σ' ρ' γ' href).1
    have hΦ' := href.2.2.1.eval_one hΦ
    have hγ' := semWf_env_stateRef ihA.1 hΦ hγ href
    have hhc' := interp_hcomp_of (hAe ▸ hATy) (by rw [← hae, ← hAe]; exact ham)
      (htube σ' ρ' γ' href.2.1 href.2.2.1.2.1 hΦ' hγ')
    rw [hhc, hhc']
    exact ⟨hae, hAe⟩
  /- natural numbers -/
  | .nat hwf => by
    refine ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ =>
      ⟨by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
          exact TyCode_univ0,
       by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
          exact WF_mem_univC (by decide) (WF_nat 0),
       fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  | .natLit n hwf => by
    refine ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ =>
      ⟨TyCode_of_WF (by decide) (WF_nat 0),
       by simp only [interp, mem_El_natC]; exact ⟨n, rfl⟩,
       fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  | .natAdd hx hy => by
    have ihx := sound_ty hU hx
    have ihy := sound_ty hU hy
    refine ⟨ihx.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    refine ⟨TyCode_of_WF (by decide) (WF_nat 0),
      by simp only [interp, mem_El_natC]; exact ⟨_, rfl⟩,
      fun σ' ρ' γ' href => ⟨by simp only [interp, (hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1], rfl⟩⟩
  | .natMul hx hy => by
    have ihx := sound_ty hU hx
    have ihy := sound_ty hU hy
    refine ⟨ihx.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    refine ⟨TyCode_of_WF (by decide) (WF_nat 0),
      by simp only [interp, mem_El_natC]; exact ⟨_, rfl⟩,
      fun σ' ρ' γ' href => ⟨by simp only [interp, (hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1], rfl⟩⟩
  | .natElim hP hz hs hn =>
    semTy_natElim (sound_ty hU hP) (sound_ty hU hz) (sound_ty hU hs) (sound_ty hU hn)
  /- orders -/
  | .le hx hy => by
    have ihx := sound_ty hU hx
    have ihy := sound_ty hU hy
    refine ⟨ihx.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    refine ⟨by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
               exact TyCode_univ0,
      by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
         exact WF_mem_univC (by decide) (WF_le 0 _ _),
      fun σ' ρ' γ' href => ⟨by simp only [interp, (hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1], rfl⟩⟩
  | .leRefl (x := x) (y := y) conv hconv hx hy hat => by
    have ihx := sound_ty hU hx
    have ihy := sound_ty hU hy
    refine ⟨ihx.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    have hResp : Respects conv (tmNatVal σ ρ γ) := fun a b hab => by
      have heq := (sound_eq hU (hconv a b hab)).2 σ ρ γ hσ hρ hΦ hγ |>.2.2.2.1
      unfold tmNatVal; rw [heq]
    have hle : tmNatVal σ ρ γ x ≤ tmNatVal σ ρ γ y := by
      have := atMost_le hResp hat
      rwa [toNum_value, toNum_value] at this
    refine ⟨TyCode_of_WF (by decide) (WF_le 0 _ _),
      by simp only [interp, mem_El_leC]; exact ⟨trivial, hle⟩,
      fun σ' ρ' γ' href => ⟨rfl, by simp only [interp, (hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1]⟩⟩
  | .leBound (a := a) (b := b) (x := x) (y := y) conv hconv hp hx hy hat => by
    have ihp := sound_ty hU hp
    have ihx := sound_ty hU hx
    have ihy := sound_ty hU hy
    refine ⟨ihp.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hpm, _⟩ := ihp.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    have hab : tmNatVal σ ρ γ a ≤ tmNatVal σ ρ γ b := (mem_El_leC.1 hpm).2
    have hResp : Respects conv (tmNatVal σ ρ γ) := fun u v huv => by
      have heq := (sound_eq hU (hconv u v huv)).2 σ ρ γ hσ hρ hΦ hγ |>.2.2.2.1
      unfold tmNatVal; rw [heq]
    have hbound := atMost_le hResp hat
    simp only [Num.value, toNum_value] at hbound
    refine ⟨TyCode_of_WF (by decide) (WF_le 0 _ _),
      by simp only [interp, mem_El_leC]; exact ⟨trivial, by unfold tmNatVal at hab hbound; omega⟩,
      fun σ' ρ' γ' href => ⟨rfl, by simp only [interp, (hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1]⟩⟩
  | .leAdd hp hq => by
    have ihp := sound_ty hU hp
    have ihq := sound_ty hU hq
    refine ⟨ihp.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hpm, hpinv⟩ := ihp.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hqm, hqinv⟩ := ihq.2 σ ρ γ hσ hρ hΦ hγ
    have hab := (mem_El_leC.1 hpm).2
    have hcd := (mem_El_leC.1 hqm).2
    refine ⟨TyCode_of_WF (by decide) (WF_le 0 _ _),
      by simp only [interp, mem_El_leC, natDecode_natVal]; exact ⟨trivial, by omega⟩,
      fun σ' ρ' γ' href => ?_⟩
    have h1 := (hpinv σ' ρ' γ' href).2
    have h2 := (hqinv σ' ρ' γ' href).2
    have h1' := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h1).1).2
    have h2' := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h2).1).2
    have ha := ZF.natV_inj h1'.1; have hb := ZF.natV_inj h1'.2
    have hc := ZF.natV_inj h2'.1; have hd := ZF.natV_inj h2'.2
    exact ⟨rfl, by simp only [interp, natDecode_natVal, ha, hb, hc, hd]⟩
  | .leMul hp hq => by
    have ihp := sound_ty hU hp
    have ihq := sound_ty hU hq
    refine ⟨ihp.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hpm, hpinv⟩ := ihp.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hqm, hqinv⟩ := ihq.2 σ ρ γ hσ hρ hΦ hγ
    have hab := (mem_El_leC.1 hpm).2
    have hcd := (mem_El_leC.1 hqm).2
    refine ⟨TyCode_of_WF (by decide) (WF_le 0 _ _),
      by simp only [interp, mem_El_leC, natDecode_natVal]; exact ⟨trivial, area_le hab hcd⟩,
      fun σ' ρ' γ' href => ?_⟩
    have h1 := (hpinv σ' ρ' γ' href).2
    have h2 := (hqinv σ' ρ' γ' href).2
    have h1' := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h1).1).2
    have h2' := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h2).1).2
    have ha := ZF.natV_inj h1'.1; have hb := ZF.natV_inj h1'.2
    have hc := ZF.natV_inj h2'.1; have hd := ZF.natV_inj h2'.2
    exact ⟨rfl, by simp only [interp, natDecode_natVal, ha, hb, hc, hd]⟩
  | .leScale hn hp => by
    have ihn := sound_ty hU hn
    have ihp := sound_ty hU hp
    refine ⟨ihn.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, hninv⟩ := ihn.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hpm, hpinv⟩ := ihp.2 σ ρ γ hσ hρ hΦ hγ
    have hab := (mem_El_leC.1 hpm).2
    refine ⟨TyCode_of_WF (by decide) (WF_le 0 _ _),
      by simp only [interp, mem_El_leC, natDecode_natVal]; exact ⟨trivial, Nat.mul_le_mul_left _ hab⟩,
      fun σ' ρ' γ' href => ?_⟩
    have h1 := (hpinv σ' ρ' γ' href).2
    have h1' := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h1).1).2
    have ha := ZF.natV_inj h1'.1; have hb := ZF.natV_inj h1'.2
    exact ⟨rfl, by simp only [interp, natDecode_natVal, (hninv σ' ρ' γ' href).1, ha, hb]⟩
  | .leRefute (x := x) (y := y) conv hconv hp href _ => by
    have ihp := sound_ty hU hp
    refine ⟨ihp.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hpm, _⟩ := ihp.2 σ ρ γ hσ hρ hΦ hγ
    have hle : tmNatVal σ ρ γ x ≤ tmNatVal σ ρ γ y := (mem_El_leC.1 hpm).2
    have hResp : Respects conv (tmNatVal σ ρ γ) := fun u v huv => by
      have heq := (sound_eq hU (hconv u v huv)).2 σ ρ γ hσ hρ hΦ hγ |>.2.2.2.1
      unfold tmNatVal; rw [heq]
    have hnot := refuted_sound hResp href
    rw [toNum_value, toNum_value] at hnot
    exact False.elim (hnot hle)
  /- bool and u32 -/
  | .bool hwf => by
    refine ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ =>
      ⟨by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
          exact TyCode_univ0,
       by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
          exact WF_mem_univC (by decide) (WF_bool 0),
       fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  | .btrue hwf => by
    refine ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ =>
      ⟨TyCode_of_WF (by decide) (WF_bool 0),
       by simp only [interp, mem_El_boolC]; exact .inl trivial,
       fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  | .bfalse hwf => by
    refine ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ =>
      ⟨TyCode_of_WF (by decide) (WF_bool 0),
       by simp only [interp, mem_El_boolC]; exact .inr trivial,
       fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  | .boolElim hP ht hf hb =>
    semTy_boolElim (sound_ty hU hP) (sound_ty hU ht) (sound_ty hU hf) (sound_ty hU hb)
  | .u32 hwf => by
    refine ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ =>
      ⟨by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
          exact TyCode_univ0,
       by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
          exact WF_mem_univC (by decide) (WF_u32 0),
       fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  | .u32Lit n hwf => by
    refine ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ =>
      ⟨TyCode_of_WF (by decide) (WF_u32 0),
       by simp only [interp, mem_El_u32C]; exact ⟨n, rfl⟩,
       fun _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  /- identity types -/
  | .idTy hA ha hb => by
    have ihA := sound_ty hU hA
    have iha := sound_ty hU ha
    have ihb := sound_ty hU hb
    refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm
    have hATy := TyCode_of_mem_univC hl hAm
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hbm, hbinv⟩ := ihb.2 σ ρ γ hσ hρ hΦ hγ
    refine ⟨hU', by simp only [interp, if_pos hATy, if_pos hl]; exact WF_mem_univC hl (WF_idTy (WF_of_mem_univC hAm) ham hbm),
      fun σ' ρ' γ' href => ?_⟩
    have hAe := (hAinv σ' ρ' γ' href).1
    exact ⟨by simp only [interp, if_pos (hAe ▸ hATy), hAe,
      (hainv σ' ρ' γ' href).1, (hbinv σ' ρ' γ' href).1], (hAinv σ' ρ' γ' href).2⟩
  | .idTyDom hI => by
    have ih := sound_ty hU hI
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hIm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hIm
    have hwf := WF_of_mem_univC hIm
    obtain ⟨_, hid⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    refine ⟨hU', by rw [hUe]; exact WF_mem_univC hl (WF_idTy_inv (hid ▸ hwf)).1,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hIeq, hUe'⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hid'⟩ := interp_idTy_inv (hIeq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    exact ⟨(idC_inj (hid.symm.trans (hIeq.trans hid'))).1, hUe'⟩
  | .idTyLeft hI => by
    have ih := sound_ty hU hI
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hIm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hIm
    have hwf := WF_of_mem_univC hIm
    obtain ⟨hATy, hid⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    refine ⟨hATy, (WF_idTy_inv (hid ▸ hwf)).2.1, fun σ' ρ' γ' href => ?_⟩
    have hIeq := (hinv σ' ρ' γ' href).1
    obtain ⟨_, hid'⟩ := interp_idTy_inv (hIeq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    obtain ⟨hAi, hai, _⟩ := idC_inj (hid.symm.trans (hIeq.trans hid'))
    exact ⟨hai, hAi⟩
  | .idTyRight hI => by
    have ih := sound_ty hU hI
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hIm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hIm
    have hwf := WF_of_mem_univC hIm
    obtain ⟨hATy, hid⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    refine ⟨hATy, (WF_idTy_inv (hid ▸ hwf)).2.2, fun σ' ρ' γ' href => ?_⟩
    have hIeq := (hinv σ' ρ' γ' href).1
    obtain ⟨_, hid'⟩ := interp_idTy_inv (hIeq ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf))
    obtain ⟨hAi, _, hbi⟩ := idC_inj (hid.symm.trans (hIeq.trans hid'))
    exact ⟨hbi, hAi⟩
  | .idRefl hA ha => semTy_idRefl (sound_ty hU hA) (sound_ty hU ha)
  | .idElim hA _ hP hd hb hp =>
    semTy_idElim (sound_ty hU hA) (sound_ty hU hP) (sound_ty hU hd) (sound_ty hU hb) (sound_ty hU hp)
  /- ordinary inductive types -/
  | .data (d := d) (ps := ps) hd hps => by
    have ihps := sound_tms hU hps
    obtain ⟨hlvl, hsem⟩ := hU _ _ hd
    refine ⟨ihps.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨ds, hσd, _, _, _, hds⟩ := hsem σ hσ
    obtain ⟨hpsMem, hpsInv⟩ := ihps.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hpsVt, hspVt, _⟩ := hds ρ γ (interpList σ ps ρ γ) hρ hpsMem
    have helVt := dataEl_mem_Vt hspVt
    refine ⟨by simp only [interp, if_pos hlvl]; exact TyCode_of_WF (succ_le_five hlvl) (WF_univ (Nat.lt_succ_self _)),
      by simp only [interp, hσd, if_pos hlvl]
         exact WF_mem_univC hlvl (WF_data hpsVt helVt (empty_not_mem_dataEl _)),
      fun σ' ρ' γ' href => ?_⟩
    have hpsEq := hpsInv σ' ρ' γ' href
    have hdlt : d < S.length := (List.getElem?_eq_some_iff.1 hd).1
    have hσd' : σ' d = some (.dataVal ds) := by rw [href.2.1 d hdlt, ← href.1 d hdlt, hσd]
    exact ⟨by simp only [interp, hσd, hσd', hpsEq], rfl⟩
  | .ctor (d := d) (c := c) (cdecl := cdecl) (ps := ps) (nrArgs := nrArgs) (recArgs := recArgs) hd hc hps hnr hrs => by
    have ihps := sound_tms hU hps
    have ihnr := sound_tms hU hnr
    have ihrs := sound_recArgs hU hrs
    obtain ⟨hlvl, hsem⟩ := hU _ _ hd
    refine ⟨ihps.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨ds, hσd, hnl, _, _, hds⟩ := hsem σ hσ
    obtain ⟨hpsMem, hpsInv⟩ := ihps.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hpsVt, hspVt, hspAt⟩ := hds ρ γ (interpList σ ps ρ γ) hρ hpsMem
    obtain ⟨hnrMem, hnrInv⟩ := ihnr.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hrsLen, hrsMem, hrsInv⟩ := ihrs.2 σ ρ γ hσ hρ hΦ hγ
    rw [teleSet_instParams] at hnrMem
    obtain ⟨nr', hnr'Len, hnr'Eq⟩ := teleSet_is_lists σ ρ _ _ _ hnrMem
    have hnrLen : (interpList σ nrArgs ρ γ).length = cdecl.nonRec.length := by
      rw [listV_inj hnr'Eq]; exact hnr'Len
    have hnlc : ds.nonRecLen[c]? = some cdecl.nonRec.length := by
      rw [hnl, List.getElem?_map, hc]; rfl
    have hDTy : TyCode (interp σ (.data d ps) ρ γ) := by
      simp only [interp, hσd]
      exact TyCode_of_WF (le_five hlvl) (WF_data hpsVt (dataEl_mem_Vt hspVt) (empty_not_mem_dataEl _))
    have hctMem : interp σ (.ctor d c ps (nrArgs.append recArgs)) ρ γ ∈ El (interp σ (.data d ps) ρ γ) := by
      simp only [interp, hσd, hnlc, El_dataC, interpList_append, List.take_left' hnrLen, List.drop_left' hnrLen]
      refine mem_dataEl_of_ctor (hspAt c cdecl hc) hnrMem hrsLen fun r hr => ?_
      have := hrsMem r hr
      simpa only [interp, hσd, El_dataC] using this
    refine ⟨hDTy, hctMem, fun σ' ρ' γ' href => ?_⟩
    have hdlt : d < S.length := (List.getElem?_eq_some_iff.1 hd).1
    have hσd' : σ' d = some (.dataVal ds) := by rw [href.2.1 d hdlt, ← href.1 d hdlt, hσd]
    have hpsEq := hpsInv σ' ρ' γ' href
    have hnrEq := hnrInv σ' ρ' γ' href
    have hrsEq := hrsInv σ' ρ' γ' href
    exact ⟨by simp only [interp, hσd, hσd', hnlc, interpList_append, hnrEq, hrsEq],
      by simp only [interp, hσd, hσd', hpsEq]⟩
  | .dataElim (d := d) (ps := ps) (P := P) (ms := ms) (t := t) hd hps hP hms ht => by
    have ihps := sound_tms hU hps
    have ihP := sound_ty hU hP
    have ihms := sound_methods hU hms
    have iht := sound_ty hU ht
    obtain ⟨_, hsem⟩ := hU _ _ hd
    refine ⟨ihps.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨ds, hσd, hnl, hspLen, hsl, hds⟩ := hsem σ hσ
    obtain ⟨hpsMem, hpsInv⟩ := ihps.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hspAt⟩ := hds ρ γ (interpList σ ps ρ γ) hρ hpsMem
    obtain ⟨hPTy, hPm, hPinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hmsAt, hmsInv⟩ := ihms.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, htm, htinv⟩ := iht.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hpiP⟩ := interp_pi_inv (TyCode_ne_empty hPTy)
    rw [hpiP, mem_El_piC] at hPm
    obtain ⟨fP, hfP, hPeq⟩ := hPm
    have hPappTy : TyCode (appVal (interp σ P ρ γ) (interp σ t ρ γ)) := by
      rw [hPeq, appVal_lamVal htm]
      have hBm := hfP _ htm
      have hBWF := (WF_pi_inv (hpiP ▸ hPTy)).2 _ htm
      obtain ⟨hl, hUe⟩ := interp_univ_inv hBWF
      rw [hUe] at hBm
      exact TyCode_of_mem_univC hl hBm
    have htmData : interp σ t ρ γ ∈ dataEl (ds.specOf (interpList σ ps ρ γ)) := by
      simpa only [interp, hσd, El_dataC] using htm
    obtain ⟨n, hn⟩ := mem_dataEl.1 htmData
    have helimMem : interp σ (.dataElim d ps P ms t) ρ γ ∈ El (interp σ (.app P t) ρ γ) := by
      simp only [interp, hσd]
      exact dataElimVal_mem_El hσd hnl (hsl _) hspAt (hspLen _) (fun c cdecl hc => by
        simpa only [Nat.zero_add] using hmsAt c cdecl hc) n _ hn
    refine ⟨hPappTy, helimMem, fun σ' ρ' γ' href => ?_⟩
    have hdlt : d < S.length := (List.getElem?_eq_some_iff.1 hd).1
    have hσd' : σ' d = some (.dataVal ds) := by rw [href.2.1 d hdlt, ← href.1 d hdlt, hσd]
    exact ⟨by simp only [interp, hσd, hσd', hpsInv σ' ρ' γ' href, hmsInv σ' ρ' γ' href, (htinv σ' ρ' γ' href).1],
      by simp only [interp, (hPinv σ' ρ' γ' href).1, (htinv σ' ρ' γ' href).1]⟩

theorem sound_tms {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx} {ts : TmList} {Δ : List Tm}
    (h : HasTms S Ψ Φ Γ ts Δ) : SemTms S Φ Γ ts Δ :=
  match h with
  | .nil hwf => ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ => ⟨mem_teleSet_nil.2 rfl, fun _ _ _ _ => rfl⟩⟩
  | .cons ha hts => by
    have iha := sound_ty hU ha
    have ihts := sound_tms hU hts
    refine ⟨iha.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨htsm, htsinv⟩ := ihts.2 σ ρ γ hσ hρ hΦ hγ
    rw [teleSet_instTele] at htsm
    refine ⟨mem_teleSet_cons.2 ⟨_, ham, _, htsm, rfl⟩, fun σ' ρ' γ' href => ?_⟩
    simp only [interpList, (hainv σ' ρ' γ' href).1, htsinv σ' ρ' γ' href]

theorem sound_recArgs {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx}
    {rs : TmList} {m : Nat} {D : Tm}
    (h : HasRecArgs S Ψ Φ Γ rs m D) : SemRecArgs S Φ Γ rs m D :=
  match h with
  | .nil hwf => ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ => ⟨rfl, fun _ h => by simp [interpList] at h, fun _ _ _ _ => rfl⟩⟩
  | .cons hr hrs => by
    have ihr := sound_ty hU hr
    have ihrs := sound_recArgs hU hrs
    refine ⟨ihr.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hrm, hrinv⟩ := ihr.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hlen, hrsm, hrsinv⟩ := ihrs.2 σ ρ γ hσ hρ hΦ hγ
    refine ⟨by simp [interpList, hlen], fun r hr' => ?_, fun σ' ρ' γ' href => ?_⟩
    · rcases List.mem_cons.1 hr' with rfl | hr'
      · exact hrm
      · exact hrsm r hr'
    · simp only [interpList, (hrinv σ' ρ' γ' href).1, hrsinv σ' ρ' γ' href]

theorem sound_methods {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx}
    {d : Nat} {ps : TmList} {P : Tm} {ctors : List CtorDecl} {base : Nat} {ms : TmList}
    (h : HasMethods S Ψ Φ Γ d ps P ctors base ms) : SemMethods S Φ Γ d ps P ctors base ms :=
  match h with
  | .nil hwf => ⟨sound_wf hU hwf, fun _ _ _ _ _ _ _ => ⟨rfl, (fun _ _ hc => by cases hc), fun _ _ _ _ => rfl⟩⟩
  | .cons hm hms => by
    have ihm := sound_ty hU hm
    have ihms := sound_methods hU hms
    refine ⟨ihm.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, hmm, hminv⟩ := ihm.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hlen, hmsAt, hmsinv⟩ := ihms.2 σ ρ γ hσ hρ hΦ hγ
    refine ⟨by simp [interpList, hlen], fun i cdecl hi => ?_, fun σ' ρ' γ' href => ?_⟩
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; simpa [interpList] using hmm
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        have := hmsAt i cdecl hi
        simpa [interpList, show base + (i + 1) = base + 1 + i by omega] using this
    · simp only [interpList, (hminv σ' ρ' γ' href).1, hmsinv σ' ρ' γ' href]

theorem sound_eqTms {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx}
    {ts us : TmList} {Δ : List Tm}
    (h : EqTms S Ψ Φ Γ ts us Δ) : SemEqTms S Φ Γ ts us Δ :=
  match h with
  | .nil hwf =>
    let hw := sound_wf hU hwf
    ⟨⟨hw, fun _ _ _ _ _ _ _ => ⟨mem_teleSet_nil.2 rfl, fun _ _ _ _ => rfl⟩⟩,
     ⟨hw, fun _ _ _ _ _ _ _ => ⟨mem_teleSet_nil.2 rfl, fun _ _ _ _ => rfl⟩⟩,
     fun _ _ _ _ _ _ _ => rfl⟩
  | .cons hab htu => by
    have ihab := sound_eq hU hab
    have ihtu := sound_eqTms hU htu
    refine ⟨⟨ihab.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩,
            ⟨ihab.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩,
            fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    · obtain ⟨_, ham, _, _, hainv⟩ := ihab.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨htsm, htsinv⟩ := ihtu.1.2 σ ρ γ hσ hρ hΦ hγ
      rw [teleSet_instTele] at htsm
      exact ⟨mem_teleSet_cons.2 ⟨_, ham, _, htsm, rfl⟩,
        fun σ' ρ' γ' href => by simp only [interpList, (hainv σ' ρ' γ' href).1, htsinv σ' ρ' γ' href]⟩
    · obtain ⟨_, _, hbm, heq, hbinv⟩ := ihab.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨husm, husinv⟩ := ihtu.2.1.2 σ ρ γ hσ hρ hΦ hγ
      rw [teleSet_instTele, heq] at husm
      exact ⟨mem_teleSet_cons.2 ⟨_, hbm, _, husm, rfl⟩,
        fun σ' ρ' γ' href => by simp only [interpList, (hbinv σ' ρ' γ' href).2.1, husinv σ' ρ' γ' href]⟩
    · simp only [interpList, (ihab.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1, ihtu.2.2 σ ρ γ hσ hρ hΦ hγ]

theorem sound_eqRecArgs {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx}
    {rs rs' : TmList} {m : Nat} {D : Tm}
    (h : EqRecArgs S Ψ Φ Γ rs rs' m D) : SemEqRecArgs S Φ Γ rs rs' m D :=
  match h with
  | .nil hwf =>
    let hw := sound_wf hU hwf
    ⟨⟨hw, fun _ _ _ _ _ _ _ => ⟨rfl, fun _ h => by simp [interpList] at h, fun _ _ _ _ => rfl⟩⟩,
     ⟨hw, fun _ _ _ _ _ _ _ => ⟨rfl, fun _ h => by simp [interpList] at h, fun _ _ _ _ => rfl⟩⟩,
     fun _ _ _ _ _ _ _ => rfl⟩
  | .cons hr hrs => by
    have ihr := sound_eq hU hr
    have ihrs := sound_eqRecArgs hU hrs
    refine ⟨⟨ihr.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩,
            ⟨ihr.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩,
            fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    · obtain ⟨_, hrm, _, _, hrinv⟩ := ihr.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hlen, hrsm, hrsinv⟩ := ihrs.1.2 σ ρ γ hσ hρ hΦ hγ
      exact ⟨by simp [interpList, hlen], fun r hr' => (List.mem_cons.1 hr').elim (· ▸ hrm) (hrsm r),
        fun σ' ρ' γ' href => by simp only [interpList, (hrinv σ' ρ' γ' href).1, hrsinv σ' ρ' γ' href]⟩
    · obtain ⟨_, _, hrm', _, hrinv⟩ := ihr.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hlen, hrsm, hrsinv⟩ := ihrs.2.1.2 σ ρ γ hσ hρ hΦ hγ
      exact ⟨by simp [interpList, hlen], fun r hr' => (List.mem_cons.1 hr').elim (· ▸ hrm') (hrsm r),
        fun σ' ρ' γ' href => by simp only [interpList, (hrinv σ' ρ' γ' href).2.1, hrsinv σ' ρ' γ' href]⟩
    · simp only [interpList, (ihr.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1, ihrs.2.2 σ ρ γ hσ hρ hΦ hγ]

theorem sound_eqMethods {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx}
    {d : Nat} {ps : TmList} {P : Tm} {ctors : List CtorDecl} {base : Nat} {ms ms' : TmList}
    (h : EqMethods S Ψ Φ Γ d ps P ctors base ms ms') : SemEqMethods S Φ Γ d ps P ctors base ms ms' :=
  match h with
  | .nil hwf =>
    let hw := sound_wf hU hwf
    ⟨⟨hw, fun _ _ _ _ _ _ _ => ⟨rfl, (fun _ _ hc => by cases hc), fun _ _ _ _ => rfl⟩⟩,
     ⟨hw, fun _ _ _ _ _ _ _ => ⟨rfl, (fun _ _ hc => by cases hc), fun _ _ _ _ => rfl⟩⟩,
     fun _ _ _ _ _ _ _ => rfl⟩
  | .cons hm hms => by
    have ihm := sound_eq hU hm
    have ihms := sound_eqMethods hU hms
    refine ⟨⟨ihm.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩,
            ⟨ihm.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩,
            fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    · obtain ⟨_, hmm, _, _, hminv⟩ := ihm.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hlen, hmsAt, hmsinv⟩ := ihms.1.2 σ ρ γ hσ hρ hΦ hγ
      refine ⟨by simp [interpList, hlen], fun i cdecl hi => ?_,
        fun σ' ρ' γ' href => by simp only [interpList, (hminv σ' ρ' γ' href).1, hmsinv σ' ρ' γ' href]⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simpa [interpList] using hmm
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        simpa [interpList, show base + (i + 1) = base + 1 + i by omega] using hmsAt i cdecl hi
    · obtain ⟨_, _, hmm', _, hminv⟩ := ihm.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hlen, hmsAt, hmsinv⟩ := ihms.2.1.2 σ ρ γ hσ hρ hΦ hγ
      refine ⟨by simp [interpList, hlen], fun i cdecl hi => ?_,
        fun σ' ρ' γ' href => by simp only [interpList, (hminv σ' ρ' γ' href).2.1, hmsinv σ' ρ' γ' href]⟩
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simpa [interpList] using hmm'
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        simpa [interpList, show base + (i + 1) = base + 1 + i by omega] using hmsAt i cdecl hi
    · simp only [interpList, (ihm.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1, ihms.2.2 σ ρ γ hσ hρ hΦ hγ]

theorem sound_eq {S : Sig} (hU : SemUnit S) {Ψ : Nat} {Φ : I} {Γ : Ctx} {t u A : Tm}
    (h : EqTm S Ψ Φ Γ t u A) : SemEq S Φ Γ t u A :=
  match h with
  | .refl ht => by
    have ih := sound_ty hU ht
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, htm, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨hA, htm, htm, rfl, fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).2⟩⟩
  | .symm he => by
    have ih := sound_eq hU he
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, ht, hu, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨hA, hu, ht, heq.symm, fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).2.1, (hinv σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).2.2⟩⟩
  | .trans h1 h2 => by
    have ih1 := sound_eq hU h1
    have ih2 := sound_eq hU h2
    refine ⟨ih1.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, ht, _, heq1, hinv1⟩ := ih1.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hv, heq2, hinv2⟩ := ih2.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨hA, ht, hv, heq1.trans heq2, fun σ' ρ' γ' href => ⟨(hinv1 σ' ρ' γ' href).1, (hinv2 σ' ρ' γ' href).2.1, (hinv1 σ' ρ' γ' href).2.2⟩⟩
  | .conv he hAB => by
    have ihe := sound_eq hU he
    have ihAB := sound_eq hU hAB
    refine ⟨ihe.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, ht, hu, heq, hinv⟩ := ihe.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hU', _, hBm, hEq, hABinv⟩ := ihAB.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hBm
    exact ⟨TyCode_of_mem_univC hl hBm, hEq ▸ ht, hEq ▸ hu, heq,
      fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).2.1, (hABinv σ' ρ' γ' href).2.1⟩⟩
  | .restrict _ hent he => by
    have ih := sound_eq hU he
    refine ⟨semWf_restrict hent ih.1, fun σ ρ γ hσ hρ hΦ' hγ =>
      ih.2 σ ρ γ hσ hρ (entails_iff.1 hent ρ hρ hΦ') hγ⟩
  | .wk (Γ := Γ) (B := B) he hB => by
    have ihe := sound_eq hU he
    have ihB := sound_ty hU hB
    have hwf : SemWf S Φ (B :: Γ) := by
      refine ⟨ihB.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
      obtain ⟨hU', hBm, hBinv⟩ := ihB.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
      rw [hUe] at hBm
      exact ⟨TyCode_of_mem_univC hl hBm, fun σ' ρ' γ' href => (hBinv σ' ρ' γ' href).1⟩
    refine ⟨hwf, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hA, ht, hu, heq, hinv⟩ := ihe.2 σ ρ (fun n => γ (n + 1)) hσ hρ hΦ hγ.1
    have hsh : ∀ σ' ρ' γ' (w : Tm), interp σ' w.shift ρ' γ' = interp σ' w ρ' (fun n => γ' (n + 1)) :=
      fun σ' ρ' γ' w => interp_ren σ' w Nat.succ id ρ' γ'
    rw [hsh σ ρ γ, hsh σ ρ γ, hsh σ ρ γ]
    refine ⟨hA, ht, hu, heq, fun σ' ρ' γ' href => ?_⟩
    rw [hsh σ' ρ' γ', hsh σ' ρ' γ', hsh σ' ρ' γ']
    exact hinv σ' ρ' (fun n => γ' (n + 1)) ⟨href.1, href.2.1, href.2.2.1, href.2.2.2.2⟩
  | .dwk (Φ := Φ) (Γ := Γ) he => by
    have ih := sound_eq hU he
    refine ⟨semWf_dshift ih.1, fun σ ρ γ hσ hρ hΦs hγ => ?_⟩
    have hρtail : K3Asg (fun n => ρ (n + 1)) := fun n => hρ (n + 1)
    have hρeq : extI (fun n => ρ (n + 1)) (ρ 0) = ρ := by funext n; cases n <;> rfl
    have hΦs' : Φ.eval (fun n => ρ (n + 1)) = .one := by
      rw [← eval_shift_extI Φ (fun n => ρ (n + 1)) (ρ 0), hρeq]; exact hΦs
    have hγ' : EnvOK σ (fun n => ρ (n + 1)) Γ γ := by
      rw [← envOK_dshift σ (fun n => ρ (n + 1)) (ρ 0) Γ γ, hρeq]; exact hγ
    obtain ⟨hA, ht, hu, heq, hinv⟩ := ih.2 σ (fun n => ρ (n + 1)) γ hσ hρtail hΦs' hγ'
    have hds : ∀ σ' ρ' γ' (w : Tm), interp σ' w.dshift ρ' γ' = interp σ' w (fun n => ρ' (n + 1)) γ' :=
      fun σ' ρ' γ' w => interp_ren σ' w id Nat.succ ρ' γ'
    rw [hds σ ρ γ, hds σ ρ γ, hds σ ρ γ]
    refine ⟨hA, ht, hu, heq, fun σ' ρ' γ' href => ?_⟩
    rw [hds σ' ρ' γ', hds σ' ρ' γ', hds σ' ρ' γ']
    exact hinv σ' (fun n => ρ' (n + 1)) γ'
      ⟨href.1, href.2.1, ⟨hρtail, fun n => href.2.2.1.2.1 (n + 1), fun n => href.2.2.1.2.2 (n + 1)⟩,
        (envEq_dshift Γ γ γ').1 href.2.2.2⟩
  | .inst (a := a) he ha => by
    have ihe := sound_eq hU he
    have iha := sound_ty hU ha
    refine ⟨iha.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hB, ht, hu, heq, hinv⟩ := ihe.2 σ ρ (extE γ (interp σ a ρ γ)) hσ hρ hΦ ⟨hγ, ham⟩
    rw [interp_inst, interp_inst, interp_inst]
    refine ⟨hB, ht, hu, heq, fun σ' ρ' γ' href => ?_⟩
    have hae := (hainv σ' ρ' γ' href).1
    rw [interp_inst, interp_inst, interp_inst, ← hae]
    exact hinv σ' ρ' (extE γ' (interp σ a ρ γ)) (stateRef_extE href)
  | .dinst (Φ := Φ) (Γ := Γ) (r := r) he _ => by
    have ih := sound_eq hU he
    refine ⟨semWf_of_dshift ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hkr := eval_k3 hρ r
    have hΦ' : Φ.shift.eval (extI ρ (r.eval ρ)) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγ' : EnvOK σ (extI ρ (r.eval ρ)) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨hA, ht, hu, heq, hinv⟩ := ih.2 σ (extI ρ (r.eval ρ)) γ hσ (k3Asg_extI hρ hkr) hΦ' hγ'
    rw [interp_dinst, interp_dinst, interp_dinst]
    refine ⟨hA, ht, hu, heq, fun σ' ρ' γ' href => ?_⟩
    rw [interp_dinst, interp_dinst, interp_dinst]
    exact hinv σ' (extI ρ' (r.eval ρ')) γ' (stateRef_extI href hkr (eval_k3 href.2.2.1.2.1 r) (href.2.2.1.eval r))
  | .ctxConv (Γ := Γ) (B := B) he hAB => by
    have ihe := sound_eq hU he
    have ihAB := sound_eq hU hAB
    have hwf : SemWf S Φ (B :: Γ) := by
      refine ⟨ihAB.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
      obtain ⟨hU', _, hBm, _, hABinv⟩ := ihAB.2 σ ρ γ hσ hρ hΦ hγ
      obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
      rw [hUe] at hBm
      exact ⟨TyCode_of_mem_univC hl hBm, fun σ' ρ' γ' href => (hABinv σ' ρ' γ' href).2.1⟩
    refine ⟨hwf, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, _, hEq, _⟩ := ihAB.2 σ ρ (fun n => γ (n + 1)) hσ hρ hΦ hγ.1
    exact ihe.2 σ ρ γ hσ hρ hΦ ⟨hγ.1, hEq.symm ▸ hγ.2⟩
  | .cumul hl hAB => by
    have ih := sound_eq hU hAB
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hBm, hEq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm hBm
    refine ⟨by simp only [interp, if_pos hl]; exact TyCode_of_WF (succ_le_five hl) (WF_univ (Nat.lt_succ_self _)),
      by simp only [interp, if_pos hl]; exact cumul_univC hl hAm,
      by simp only [interp, if_pos hl]; exact cumul_univC hl hBm,
      hEq, fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).2.1, rfl⟩⟩
  | .constDelta hk hwf => by
    have ihwf := sound_wf hU hwf
    obtain ⟨hlvl, hsem, hinv⟩ := hU _ _ hk
    refine ⟨ihwf, fun σ ρ γ hσ hρ _ _ => ?_⟩
    obtain ⟨hty, hbody, hσk⟩ := hsem σ ρ γ hσ hρ
    refine ⟨TyCode_of_mem_univC hlvl hty, by simp only [interp, hσk]; exact hbody, hbody,
      by simp only [interp, hσk], fun σ' ρ' γ' href => ?_⟩
    have hst : StateRef S [] σ ρ γ σ' ρ' γ' := ⟨href.1, href.2.1, href.2.2.1, trivial⟩
    obtain ⟨_, _, hσk'⟩ := hsem σ' ρ' γ' href.2.1 href.2.2.1.2.1
    obtain ⟨htyEq, hbodyEq⟩ := hinv σ ρ γ σ' ρ' γ' hst
    exact ⟨by simp only [interp, hσk, hσk']; exact hbodyEq, hbodyEq, htyEq⟩
  | .absurd h0 ht _ => by
    have iht := sound_ty hU ht
    refine ⟨iht.1, fun _ ρ _ _ hρ hΦ _ => ?_⟩
    have h := entails_iff.1 h0 ρ hρ hΦ
    simp [I.eval] at h
  | .local (φ := φ) (ψ := ψ) _ _ hor ht _ h1 h2 => by
    have iht := sound_ty hU ht
    have ih1 := sound_eq hU h1
    have ih2 := sound_eq hU h2
    refine ⟨iht.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hor1 : φ.eval ρ = .one ∨ ψ.eval ρ = .one :=
      (join_one_iff_k3 (eval_k3 hρ φ) (eval_k3 hρ ψ)).1 (entails_iff.1 hor ρ hρ hΦ)
    rcases hor1 with hφ1 | hψ1
    · exact ih1.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hφ1⟩) hγ
    · exact ih2.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hψ1⟩) hγ
  | .face (i := i) (d := d) _ hlit _ ht => by
    refine semEq_of_eq_left (sound_ty hU ht) fun σ ρ γ _ hρ hΦ _ => ?_
    have h1 := entails_iff.1 hlit ρ hρ hΦ
    have hρi : ρ i = (I.ofDir d).eval ρ := by
      cases d <;> simp_all [I.lit, I.ofDir, I.eval, neg_one_iff]
    exact (interp_dset_eq σ _ i d ρ γ hρi).symm
  | .faceU (i := i) (d := d) _ hlit ht => by
    refine semEq_of_eq_left (sound_ty hU ht) fun σ ρ γ _ hρ hΦ _ => ?_
    have h1 := entails_iff.1 hlit ρ hρ hΦ
    have hρi : ρ i = (I.ofDir d).eval ρ := by
      cases d <;> simp_all [I.lit, I.ofDir, I.eval, neg_one_iff]
    exact (interp_dset_eq σ _ i d ρ γ hρi).symm
  /- congruence -/
  | .pi (A := A) (A' := A') (B := B) (B' := B') (l := l) hA hB => by
    have ihA := sound_eq hU hA
    have ihB := sound_eq hU hB
    refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hAm', hAeq, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm hAm'
    have hATy := TyCode_of_mem_univC hl hAm
    have hATy' := TyCode_of_mem_univC hl hAm'
    have hBwf : ∀ x ∈ El (interp σ A ρ γ), WF l (interp σ B ρ (extE γ x)) := fun x hx => by
      have hm := (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.1
      simp only [interp, if_pos hl] at hm; exact WF_of_mem_univC hm
    have hBwf' : ∀ x ∈ El (interp σ A' ρ γ), WF l (interp σ B' ρ (extE γ x)) := fun x hx => by
      have hm := (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.1
      simp only [interp, if_pos hl] at hm; exact WF_of_mem_univC hm
    refine ⟨hU',
      by simp only [interp, if_pos hATy, if_pos hl]; exact WF_mem_univC hl (WF_pi (WF_of_mem_univC hAm) hBwf),
      by simp only [interp, if_pos hATy', if_pos hl]; exact WF_mem_univC hl (WF_pi (WF_of_mem_univC hAm') hBwf'),
      by simp only [interp, if_pos hATy', hAeq]
         exact piC_congr fun x hx => (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.2.1,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hAi, hAi', hUi⟩ := hAinv σ' ρ' γ' href
    refine ⟨?_, ?_, hUi⟩
    · simp only [interp, if_pos hATy, ← hAi]
      exact piC_congr fun x hx => (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2.2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.1
    · simp only [interp, if_pos hATy', ← hAi']
      exact piC_congr fun x hx => (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.2.1
  | .lam hP ht => by
    have ihP := sound_ty hU hP
    have iht := sound_eq hU ht
    refine ⟨ihP.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hPm, hPinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hPm
    have hPTy := TyCode_of_mem_univC hl hPm
    obtain ⟨hATy, hpi⟩ := interp_pi_inv (TyCode_ne_empty hPTy)
    refine ⟨hPTy,
      by rw [hpi, mem_El_piC]; exact ⟨_, fun x hx => (iht.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.1, by simp only [interp, if_pos hATy]⟩,
      by rw [hpi, mem_El_piC]; exact ⟨_, fun x hx => (iht.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2.1, by simp only [interp, if_pos hATy]⟩,
      by simp only [interp, if_pos hATy]; exact lamVal_congr fun x hx => (iht.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2.2.1,
      fun σ' ρ' γ' href => ?_⟩
    have hPeq := (hPinv σ' ρ' γ' href).1
    obtain ⟨hATy', hpi'⟩ := interp_pi_inv (hPeq ▸ TyCode_ne_empty hPTy)
    have hAe := (piC_inj (hpi.symm.trans (hPeq.trans hpi'))).1
    refine ⟨?_, ?_, hPeq⟩
    · simp only [interp, if_pos hATy, ← hAe]
      exact lamVal_congr fun x hx => (iht.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2.2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.1
    · simp only [interp, if_pos hATy, ← hAe]
      exact lamVal_congr fun x hx => (iht.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2.2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.2.1
  | .app hf ha => by
    have ihf := sound_eq hU hf
    have iha := sound_eq hU ha
    refine ⟨ihf.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hfm, hfm', hfeq, hfinv⟩ := ihf.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, ham, _, haeq, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hpi⟩ := interp_pi_inv (TyCode_ne_empty hPTy)
    have hBWF := (WF_pi_inv (hpi ▸ hPTy)).2
    rw [hpi, mem_El_piC] at hfm
    obtain ⟨fv, hfv, hfveq⟩ := hfm
    rw [interp_inst]
    refine ⟨hBWF _ ham,
      by simp only [interp, hfveq, appVal_lamVal ham]; exact hfv _ ham,
      by simp only [interp, ← hfeq, ← haeq, hfveq, appVal_lamVal ham]; exact hfv _ ham,
      by simp only [interp, hfeq, haeq],
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hfi, hfi', hPi⟩ := hfinv σ' ρ' γ' href
    obtain ⟨hai, hai', _⟩ := hainv σ' ρ' γ' href
    obtain ⟨_, hpi'⟩ := interp_pi_inv (hPi ▸ TyCode_ne_empty hPTy)
    have hBe := (piC_inj (hpi.symm.trans (hPi.trans hpi'))).2 _ ham
    rw [interp_inst, ← hai]
    exact ⟨by simp only [interp, hfi, hai], by simp only [interp, hfi', hai'], hBe⟩
  | .sigma (A := A) (A' := A') (B := B) (B' := B') (l := l) hA hB => by
    have ihA := sound_eq hU hA
    have ihB := sound_eq hU hB
    refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hAm', hAeq, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm hAm'
    have hATy := TyCode_of_mem_univC hl hAm
    have hATy' := TyCode_of_mem_univC hl hAm'
    have hBwf : ∀ x ∈ El (interp σ A ρ γ), WF l (interp σ B ρ (extE γ x)) := fun x hx => by
      have hm := (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.1
      simp only [interp, if_pos hl] at hm; exact WF_of_mem_univC hm
    have hBwf' : ∀ x ∈ El (interp σ A' ρ γ), WF l (interp σ B' ρ (extE γ x)) := fun x hx => by
      have hm := (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.1
      simp only [interp, if_pos hl] at hm; exact WF_of_mem_univC hm
    refine ⟨hU',
      by simp only [interp, if_pos hATy, if_pos hl]; exact WF_mem_univC hl (WF_sigma (WF_of_mem_univC hAm) hBwf),
      by simp only [interp, if_pos hATy', if_pos hl]; exact WF_mem_univC hl (WF_sigma (WF_of_mem_univC hAm') hBwf'),
      by simp only [interp, if_pos hATy', hAeq]
         exact sigmaC_congr fun x hx => (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.2.1,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hAi, hAi', hUi⟩ := hAinv σ' ρ' γ' href
    refine ⟨?_, ?_, hUi⟩
    · simp only [interp, if_pos hATy, ← hAi]
      exact sigmaC_congr fun x hx => (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hx⟩).2.2.2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.1
    · simp only [interp, if_pos hATy', ← hAi']
      exact sigmaC_congr fun x hx => (ihB.2 σ ρ (extE γ x) hσ hρ hΦ ⟨hγ, hAeq ▸ hx⟩).2.2.2.2 σ' ρ' (extE γ' x) (stateRef_extE href) |>.2.1
  | .pair hS ha hb => by
    have ihS := sound_ty hU hS
    have iha := sound_eq hU ha
    have ihb := sound_eq hU hb
    refine ⟨ihS.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hSm, hSinv⟩ := ihS.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hSm
    have hSTy := TyCode_of_mem_univC hl hSm
    obtain ⟨_, hsg⟩ := interp_sigma_inv (TyCode_ne_empty hSTy)
    obtain ⟨_, ham, _, haeq, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hbm, _, hbeq, hbinv⟩ := ihb.2 σ ρ γ hσ hρ hΦ hγ
    rw [interp_inst] at hbm
    refine ⟨hSTy,
      by rw [hsg, mem_El_sigmaC]; exact ⟨_, ham, _, hbm, rfl⟩,
      by rw [hsg, mem_El_sigmaC]; exact ⟨_, haeq ▸ ham, _, by rw [← haeq, ← hbeq]; exact hbm, rfl⟩,
      by simp only [interp, haeq, hbeq],
      fun σ' ρ' γ' href => ⟨by simp only [interp, (hainv σ' ρ' γ' href).1, (hbinv σ' ρ' γ' href).1],
        by simp only [interp, (hainv σ' ρ' γ' href).2.1, (hbinv σ' ρ' γ' href).2.1],
        (hSinv σ' ρ' γ' href).1⟩⟩
  | .fst hp => by
    have ih := sound_eq hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hSTy, hpm, _, hpeq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hATy, hsg⟩ := interp_sigma_inv (TyCode_ne_empty hSTy)
    rw [hsg, mem_El_sigmaC] at hpm
    obtain ⟨x, hx, _, _, hpv⟩ := hpm
    refine ⟨hATy, by simp only [interp, hpv, fstVal_pairVal]; exact hx,
      by simp only [interp, ← hpeq, hpv, fstVal_pairVal]; exact hx,
      by simp only [interp, hpeq], fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpi, hpi', hSi⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hsg'⟩ := interp_sigma_inv (hSi ▸ TyCode_ne_empty hSTy)
    exact ⟨by simp only [interp, hpi], by simp only [interp, hpi'], (sigmaC_inj (hsg.symm.trans (hSi.trans hsg'))).1⟩
  | .snd (p := p) hp => by
    have ih := sound_eq hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hSTy, hpm, _, hpeq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hsg⟩ := interp_sigma_inv (TyCode_ne_empty hSTy)
    have hBWF := (WF_sigma_inv (hsg ▸ hSTy)).2
    rw [hsg, mem_El_sigmaC] at hpm
    obtain ⟨x, hx, y, hy, hpv⟩ := hpm
    have hfst : interp σ (.fst p) ρ γ = x := by simp only [interp, hpv, fstVal_pairVal]
    rw [interp_inst, hfst]
    refine ⟨hBWF x hx, by simp only [interp, hpv, sndVal_pairVal]; exact hy,
      by simp only [interp, ← hpeq, hpv, sndVal_pairVal]; exact hy,
      by simp only [interp, hpeq], fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpi, hpi', hSi⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hsg'⟩ := interp_sigma_inv (hSi ▸ TyCode_ne_empty hSTy)
    have hfst' : interp σ' (.fst p) ρ' γ' = x := by simp only [interp, ← hpi, hpv, fstVal_pairVal]
    rw [interp_inst, hfst']
    exact ⟨by simp only [interp, hpi], by simp only [interp, hpi'], (sigmaC_inj (hsg.symm.trans (hSi.trans hsg'))).2 x hx⟩
  | .path (Φ := Φ) (Γ := Γ) (A := A) (A' := A') hA ha hb => by
    have ihA := sound_eq hU hA
    have iha := sound_eq hU ha
    have ihb := sound_eq hU hb
    refine ⟨iha.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨hU', hAma, hAma', hAeq, hAinv⟩ := ihA.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAma hAma'
    have hATya := TyCode_of_mem_univC hl hAma
    have hA0 : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have hA1 : interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have hA0' : interp σ A' (extI ρ .zero) γ = interp σ A' (extI ρ .a) γ :=
      (hAinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).2.1.symm
    have hA1' : interp σ A' (extI ρ .one) γ = interp σ A' (extI ρ .a) γ :=
      (hAinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).2.1.symm
    obtain ⟨_, ham, ham', haeq, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hbm, hbm', hbeq, hbinv⟩ := ihb.2 σ ρ γ hσ hρ hΦ hγ
    rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0] at ham ham'
    rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1] at hbm hbm'
    have hcond : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ ∧
        interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ ∧ TyCode (interp σ A (extI ρ .a) γ) :=
      ⟨hA0, hA1, hATya⟩
    have hcond' : interp σ A' (extI ρ .zero) γ = interp σ A' (extI ρ .a) γ ∧
        interp σ A' (extI ρ .one) γ = interp σ A' (extI ρ .a) γ ∧ TyCode (interp σ A' (extI ρ .a) γ) :=
      ⟨hA0', hA1', hAeq ▸ hATya⟩
    refine ⟨hU',
      by simp only [interp, if_pos hcond, if_pos hl]; exact WF_mem_univC hl (WF_path (WF_of_mem_univC hAma) ham hbm),
      by simp only [interp, if_pos hcond', if_pos hl]
         exact WF_mem_univC hl (WF_path (WF_of_mem_univC hAma') (hAeq ▸ ham') (hAeq ▸ hbm')),
      by dsimp only [interp]; rw [if_pos hcond, if_pos hcond', hAeq, haeq, hbeq],
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hAa1, hAa2, _⟩ := hAinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))
    have hA0r : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa1
    have hA1r : interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa1
    have hA0r' : interp σ' A' (extI ρ' .zero) γ' = interp σ' A' (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).2.1.symm.trans hAa2
    have hA1r' : interp σ' A' (extI ρ' .one) γ' = interp σ' A' (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).2.1.symm.trans hAa2
    have hcondr : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' ∧
        interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' ∧ TyCode (interp σ' A (extI ρ' .a) γ') :=
      ⟨hA0r, hA1r, hAa1 ▸ hATya⟩
    have hcondr' : interp σ' A' (extI ρ' .zero) γ' = interp σ' A' (extI ρ' .a) γ' ∧
        interp σ' A' (extI ρ' .one) γ' = interp σ' A' (extI ρ' .a) γ' ∧ TyCode (interp σ' A' (extI ρ' .a) γ') :=
      ⟨hA0r', hA1r', hAa2 ▸ hAeq ▸ hATya⟩
    refine ⟨?_, ?_, rfl⟩
    · dsimp only [interp]; rw [if_pos hcond, if_pos hcondr, hAa1, (hainv σ' ρ' γ' href).1, (hbinv σ' ρ' γ' href).1]
    · dsimp only [interp]; rw [if_pos hcond', if_pos hcondr', hAa2, (hainv σ' ρ' γ' href).2.1, (hbinv σ' ρ' γ' href).2.1]
  | .plam (Φ := Φ) (Γ := Γ) _ ht ht' he => by
    have iht := sound_ty hU ht
    have iht' := sound_ty hU ht'
    have ihe := sound_eq hU he
    refine ⟨iht.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, htm, htinv⟩ := iht.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, htm', htinv'⟩ := iht'.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hpl⟩ := interp_plam_inv (TyCode_mem_ne_empty hPTy htm)
    obtain ⟨_, _, hpl'⟩ := interp_plam_inv (TyCode_mem_ne_empty hPTy htm')
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    have hteq := (ihe.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa).2.2.2.1
    exact ⟨hPTy, htm, htm', by rw [hpl, hpl', hteq],
      fun σ' ρ' γ' href => ⟨(htinv σ' ρ' γ' href).1, (htinv' σ' ρ' γ' href).1, (htinv σ' ρ' γ' href).2⟩⟩
  | .papp (r := r) hp _ _ _ => by
    have ih := sound_eq hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hpm, hpm', hpeq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hA0, hA1, hATy, hpe⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    rw [hpe, mem_El_pathC] at hpm hpm'
    have hAr := const_line_dinst (r := r) hρ hA0 hA1
    refine ⟨hAr.symm ▸ hATy, by simp only [interp, hAr]; exact hpm.1,
      by simp only [interp, hAr]; exact hpm'.1, hpeq, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpi, hpi', hPi⟩ := hinv σ' ρ' γ' href
    obtain ⟨hA0', hA1', _, hpe'⟩ := interp_path_inv (hPi ▸ TyCode_ne_empty hPTy)
    have hAr' := const_line_dinst (r := r) href.2.2.1.2.1 hA0' hA1'
    exact ⟨hpi, hpi', by rw [hAr, hAr']; exact (pathC_inj (hpe.symm.trans (hPi.trans hpe'))).1⟩
  | .split (φ := φ) (ψ := ψ) (t := t) (t' := t') (u := u) (u' := u') hs hs' ht hu => by
    have ihs := sound_ty hU hs
    have ihs' := sound_ty hU hs'
    have iht := sound_eq hU ht
    have ihu := sound_eq hU hu
    refine ⟨ihs.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hT, hsm, hsinv⟩ := ihs.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hsm', hsinv'⟩ := ihs'.2 σ ρ γ hσ hρ hΦ hγ
    have hne := TyCode_mem_ne_empty hT hsm
    have heq : interp σ (.split φ t ψ u) ρ γ = interp σ (.split φ t' ψ u') ρ γ := by
      dsimp only [interp] at hne ⊢
      by_cases hφ1 : φ.eval ρ = .one
      · have hteq := (iht.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hφ1⟩) hγ).2.2.2.1
        by_cases hψ1 : ψ.eval ρ = .one
        · have hueq := (ihu.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hψ1⟩) hγ).2.2.2.1
          have hboth : φ.eval ρ = .one ∧ ψ.eval ρ = .one := ⟨hφ1, hψ1⟩
          simp only [if_pos hboth] at hne ⊢
          split at hne
          · next htu => rw [if_pos htu, if_pos (hteq.symm.trans (htu.trans hueq)), hteq]
          · exact absurd rfl hne
        · have hnot : ¬ (φ.eval ρ = .one ∧ ψ.eval ρ = .one) := fun h => hψ1 h.2
          simp only [if_neg hnot, if_pos hφ1, hteq]
      · by_cases hψ1 : ψ.eval ρ = .one
        · have hueq := (ihu.2 σ ρ γ hσ hρ (eval_cof_one.2 ⟨hΦ, hψ1⟩) hγ).2.2.2.1
          have hnot : ¬ (φ.eval ρ = .one ∧ ψ.eval ρ = .one) := fun h => hφ1 h.1
          simp only [if_neg hnot, if_neg hφ1, if_pos hψ1, hueq]
        · have hnot : ¬ (φ.eval ρ = .one ∧ ψ.eval ρ = .one) := fun h => hφ1 h.1
          simp only [if_neg hnot, if_neg hφ1, if_neg hψ1] at hne
          exact absurd rfl hne
    exact ⟨hT, hsm, hsm', heq,
      fun σ' ρ' γ' href => ⟨(hsinv σ' ρ' γ' href).1, (hsinv' σ' ρ' γ' href).1, (hsinv σ' ρ' γ' href).2⟩⟩
  | .transp htr htr' _ _ _ ha => by
    have ihtr := sound_ty hU htr
    have ihtr' := sound_ty hU htr'
    have iha := sound_eq hU ha
    refine ⟨ihtr.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hT, hm, hinv⟩ := ihtr.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hm', hinv'⟩ := ihtr'.2 σ ρ γ hσ hρ hΦ hγ
    have h1 := (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
    have h2 := (interp_transp_inv (TyCode_mem_ne_empty hT hm')).2.2.2.2
    have haeq := (iha.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1
    exact ⟨hT, hm, hm', h1.trans (haeq.trans h2.symm),
      fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).1, (hinv' σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).2⟩⟩
  | .hcomp hhc hhc' _ _ _ _ ha => by
    have ihhc := sound_ty hU hhc
    have ihhc' := sound_ty hU hhc'
    have iha := sound_eq hU ha
    refine ⟨ihhc.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hT, hm, hinv⟩ := ihhc.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hm', hinv'⟩ := ihhc'.2 σ ρ γ hσ hρ hΦ hγ
    have h1 := (interp_hcomp_inv (TyCode_mem_ne_empty hT hm)).2.2.2
    have h2 := (interp_hcomp_inv (TyCode_mem_ne_empty hT hm')).2.2.2
    have haeq := (iha.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1
    exact ⟨hT, hm, hm', h1.trans (haeq.trans h2.symm),
      fun σ' ρ' γ' href => ⟨(hinv σ' ρ' γ' href).1, (hinv' σ' ρ' γ' href).1, (hinv σ' ρ' γ' href).2⟩⟩
  | .ipi (Φ := Φ) (Γ := Γ) (A := A) (A' := A') hwf hA => by
    have ihwf := sound_wf hU hwf
    have ihA := sound_eq hU hA
    refine ⟨ihwf, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨hU', hAma, hAma', hAeq, hAinv⟩ := ihA.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAma hAma'
    have hATya := TyCode_of_mem_univC hl hAma
    have hA0 : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have hA1 : interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ :=
      (hAinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have hA0' : interp σ A' (extI ρ .zero) γ = interp σ A' (extI ρ .a) γ :=
      (hAinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).2.1.symm
    have hA1' : interp σ A' (extI ρ .one) γ = interp σ A' (extI ρ .a) γ :=
      (hAinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).2.1.symm
    have hcond : interp σ A (extI ρ .zero) γ = interp σ A (extI ρ .a) γ ∧
        interp σ A (extI ρ .one) γ = interp σ A (extI ρ .a) γ ∧ TyCode (interp σ A (extI ρ .a) γ) :=
      ⟨hA0, hA1, hATya⟩
    have hcond' : interp σ A' (extI ρ .zero) γ = interp σ A' (extI ρ .a) γ ∧
        interp σ A' (extI ρ .one) γ = interp σ A' (extI ρ .a) γ ∧ TyCode (interp σ A' (extI ρ .a) γ) :=
      ⟨hA0', hA1', hAeq ▸ hATya⟩
    refine ⟨hU',
      by simp only [interp, if_pos hcond, if_pos hl]; exact WF_mem_univC hl (WF_ipi (WF_of_mem_univC hAma)),
      by simp only [interp, if_pos hcond', if_pos hl]; exact WF_mem_univC hl (WF_ipi (WF_of_mem_univC hAma')),
      by dsimp only [interp]; rw [if_pos hcond, if_pos hcond', hAeq],
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hAa1, hAa2, _⟩ := hAinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))
    have hA0r : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa1
    have hA1r : interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hAa1
    have hA0r' : interp σ' A' (extI ρ' .zero) γ' = interp σ' A' (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).2.1.symm.trans hAa2
    have hA1r' : interp σ' A' (extI ρ' .one) γ' = interp σ' A' (extI ρ' .a) γ' :=
      (hAinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).2.1.symm.trans hAa2
    have hcondr : interp σ' A (extI ρ' .zero) γ' = interp σ' A (extI ρ' .a) γ' ∧
        interp σ' A (extI ρ' .one) γ' = interp σ' A (extI ρ' .a) γ' ∧ TyCode (interp σ' A (extI ρ' .a) γ') :=
      ⟨hA0r, hA1r, hAa1 ▸ hATya⟩
    have hcondr' : interp σ' A' (extI ρ' .zero) γ' = interp σ' A' (extI ρ' .a) γ' ∧
        interp σ' A' (extI ρ' .one) γ' = interp σ' A' (extI ρ' .a) γ' ∧ TyCode (interp σ' A' (extI ρ' .a) γ') :=
      ⟨hA0r', hA1r', hAa2 ▸ hAeq ▸ hATya⟩
    refine ⟨?_, ?_, rfl⟩
    · dsimp only [interp]; rw [if_pos hcond, if_pos hcondr, hAa1]
    · dsimp only [interp]; rw [if_pos hcond', if_pos hcondr', hAa2]
  | .ilam (Φ := Φ) (Γ := Γ) (t := t) (t' := t') hI ht => by
    have ihI := sound_ty hU hI
    have iht := sound_eq hU ht
    refine ⟨ihI.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hIm, hIinv⟩ := ihI.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hIm
    have hITy := TyCode_of_mem_univC hl hIm
    obtain ⟨_, _, _, hie⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
    have hΦa : Φ.shift.eval (extI ρ .a) = .one := by rw [eval_shift_extI]; exact hΦ
    have hγa : EnvOK σ (extI ρ .a) Γ.dshift γ := (envOK_dshift ..).2 hγ
    obtain ⟨_, hta, hta', hteq, htinv⟩ := iht.2 σ (extI ρ .a) γ hσ (k3Asg_extI hρ (by decide)) hΦa hγa
    have ht0 : interp σ t (extI ρ .zero) γ = interp σ t (extI ρ .a) γ :=
      (htinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have ht1 : interp σ t (extI ρ .one) γ = interp σ t (extI ρ .a) γ :=
      (htinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).1.symm
    have ht0' : interp σ t' (extI ρ .zero) γ = interp σ t' (extI ρ .a) γ :=
      (htinv σ (extI ρ .zero) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).2.1.symm
    have ht1' : interp σ t' (extI ρ .one) γ = interp σ t' (extI ρ .a) γ :=
      (htinv σ (extI ρ .one) γ (stateRef_extI (stateRef_refl hσ hρ) (by decide) (by decide) (.inr rfl))).2.1.symm
    refine ⟨hITy, by rw [hie, El_ipiC, interp_plam_of ht0 ht1]; exact hta,
      by rw [hie, El_ipiC, interp_plam_of ht0' ht1']; exact hta',
      by rw [interp_plam_of ht0 ht1, interp_plam_of ht0' ht1', hteq],
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hti1, hti2, _⟩ := htinv σ' (extI ρ' .a) γ' (stateRef_extI href (by decide) (by decide) (.inl rfl))
    have ht0r : interp σ' t (extI ρ' .zero) γ' = interp σ' t (extI ρ' .a) γ' :=
      (htinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hti1
    have ht1r : interp σ' t (extI ρ' .one) γ' = interp σ' t (extI ρ' .a) γ' :=
      (htinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).1.symm.trans hti1
    have ht0r' : interp σ' t' (extI ρ' .zero) γ' = interp σ' t' (extI ρ' .a) γ' :=
      (htinv σ' (extI ρ' .zero) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).2.1.symm.trans hti2
    have ht1r' : interp σ' t' (extI ρ' .one) γ' = interp σ' t' (extI ρ' .a) γ' :=
      (htinv σ' (extI ρ' .one) γ' (stateRef_extI href (by decide) (by decide) (.inr rfl))).2.1.symm.trans hti2
    rw [interp_plam_of ht0 ht1, interp_plam_of ht0r ht1r, interp_plam_of ht0' ht1', interp_plam_of ht0r' ht1r']
    exact ⟨hti1, hti2, (hIinv σ' ρ' γ' href).1⟩
  | .iapp (r := r) hp _ _ _ => by
    have ih := sound_eq hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hITy, hpm, hpm', hpeq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hA0, hA1, hATy, hie⟩ := interp_ipi_inv (TyCode_ne_empty hITy)
    rw [hie, El_ipiC] at hpm hpm'
    have hAr := const_line_dinst (r := r) hρ hA0 hA1
    refine ⟨hAr.symm ▸ hATy, by simp only [interp, hAr]; exact hpm,
      by simp only [interp, hAr]; exact hpm', hpeq, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpi, hpi', hIi⟩ := hinv σ' ρ' γ' href
    obtain ⟨hA0', hA1', _, hie'⟩ := interp_ipi_inv (hIi ▸ TyCode_ne_empty hITy)
    have hAr' := const_line_dinst (r := r) href.2.2.1.2.1 hA0' hA1'
    exact ⟨hpi, hpi', by rw [hAr, hAr']; exact ipiC_inj (hie.symm.trans (hIi.trans hie'))⟩
  /- injectivity -/
  | .piInjDom hP => by
    have ih := sound_eq hU hP
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨_, hpi1⟩ := interp_pi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hpi2⟩ := interp_pi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    refine ⟨hU', by rw [hUe]; exact WF_mem_univC hl (WF_pi_inv (hpi1 ▸ hwf1)).1,
      by rw [hUe]; exact WF_mem_univC hl (WF_pi_inv (hpi2 ▸ hwf2)).1,
      (piC_inj (hpi1.symm.trans (heq.trans hpi2))).1, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hpi1'⟩ := interp_pi_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hpi2'⟩ := interp_pi_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    exact ⟨(piC_inj (hpi1.symm.trans (hi1.trans hpi1'))).1, (piC_inj (hpi2.symm.trans (hi2.trans hpi2'))).1, hUi⟩
  | .piInjCod hP ha => by
    have ihP := sound_eq hU hP
    have iha := sound_ty hU ha
    refine ⟨ihP.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨_, hpi1⟩ := interp_pi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hpi2⟩ := interp_pi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    obtain ⟨hAeq, hBeq⟩ := piC_inj (hpi1.symm.trans (heq.trans hpi2))
    rw [interp_inst, interp_inst]
    refine ⟨hU', by rw [hUe]; exact WF_mem_univC hl ((WF_pi_inv (hpi1 ▸ hwf1)).2 _ ham),
      by rw [hUe]; exact WF_mem_univC hl ((WF_pi_inv (hpi2 ▸ hwf2)).2 _ (hAeq ▸ ham)),
      hBeq _ ham, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv σ' ρ' γ' href
    have hae := (hainv σ' ρ' γ' href).1
    obtain ⟨_, hpi1'⟩ := interp_pi_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hpi2'⟩ := interp_pi_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    rw [interp_inst, interp_inst, ← hae]
    exact ⟨(piC_inj (hpi1.symm.trans (hi1.trans hpi1'))).2 _ ham,
      (piC_inj (hpi2.symm.trans (hi2.trans hpi2'))).2 _ (hAeq ▸ ham), hUi⟩
  | .sigmaInjDom hS => by
    have ih := sound_eq hU hS
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨_, hsg1⟩ := interp_sigma_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hsg2⟩ := interp_sigma_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    refine ⟨hU', by rw [hUe]; exact WF_mem_univC hl (WF_sigma_inv (hsg1 ▸ hwf1)).1,
      by rw [hUe]; exact WF_mem_univC hl (WF_sigma_inv (hsg2 ▸ hwf2)).1,
      (sigmaC_inj (hsg1.symm.trans (heq.trans hsg2))).1, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hsg1'⟩ := interp_sigma_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hsg2'⟩ := interp_sigma_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    exact ⟨(sigmaC_inj (hsg1.symm.trans (hi1.trans hsg1'))).1, (sigmaC_inj (hsg2.symm.trans (hi2.trans hsg2'))).1, hUi⟩
  | .sigmaInjCod hS ha => by
    have ihS := sound_eq hU hS
    have iha := sound_ty hU ha
    refine ⟨ihS.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ihS.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, ham, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨_, hsg1⟩ := interp_sigma_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hsg2⟩ := interp_sigma_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    obtain ⟨hAeq, hBeq⟩ := sigmaC_inj (hsg1.symm.trans (heq.trans hsg2))
    rw [interp_inst, interp_inst]
    refine ⟨hU', by rw [hUe]; exact WF_mem_univC hl ((WF_sigma_inv (hsg1 ▸ hwf1)).2 _ ham),
      by rw [hUe]; exact WF_mem_univC hl ((WF_sigma_inv (hsg2 ▸ hwf2)).2 _ (hAeq ▸ ham)),
      hBeq _ ham, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv σ' ρ' γ' href
    have hae := (hainv σ' ρ' γ' href).1
    obtain ⟨_, hsg1'⟩ := interp_sigma_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hsg2'⟩ := interp_sigma_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    rw [interp_inst, interp_inst, ← hae]
    exact ⟨(sigmaC_inj (hsg1.symm.trans (hi1.trans hsg1'))).2 _ ham,
      (sigmaC_inj (hsg2.symm.trans (hi2.trans hsg2'))).2 _ (hAeq ▸ ham), hUi⟩
  | .pathInjLine (r := r) hP _ => by
    have ih := sound_eq hU hP
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨hA0, hA1, _, hp1⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨hA0', hA1', _, hp2⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    have hAr := const_line_dinst (r := r) hρ hA0 hA1
    have hAr' := const_line_dinst (r := r) hρ hA0' hA1'
    have hAeq := (pathC_inj (hp1.symm.trans (heq.trans hp2))).1
    refine ⟨hU', by rw [hUe, hAr]; exact WF_mem_univC hl (WF_path_inv (hp1 ▸ hwf1)).1,
      by rw [hUe, hAr']; exact WF_mem_univC hl (WF_path_inv (hp2 ▸ hwf2)).1,
      by rw [hAr, hAr', hAeq], fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv σ' ρ' γ' href
    obtain ⟨hA0r, hA1r, _, hp1'⟩ := interp_path_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨hA0r', hA1r', _, hp2'⟩ := interp_path_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    exact ⟨by rw [hAr, const_line_dinst (r := r) href.2.2.1.2.1 hA0r hA1r]; exact (pathC_inj (hp1.symm.trans (hi1.trans hp1'))).1,
      by rw [hAr', const_line_dinst (r := r) href.2.2.1.2.1 hA0r' hA1r']; exact (pathC_inj (hp2.symm.trans (hi2.trans hp2'))).1, hUi⟩
  | .pathInjLeft (A := A) hP => by
    have ih := sound_eq hU hP
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨hA0, _, hATy, hp1⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, _, _, hp2⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    obtain ⟨hAeq, haeq, _⟩ := pathC_inj (hp1.symm.trans (heq.trans hp2))
    have hAd0 : interp σ (A.dinst .zero) ρ γ = interp σ A (extI ρ .a) γ := by
      rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0]
    refine ⟨hAd0.symm ▸ hATy, by rw [hAd0]; exact (WF_path_inv (hp1 ▸ hwf1)).2.1,
      by rw [hAd0, hAeq]; exact (WF_path_inv (hp2 ▸ hwf2)).2.1, haeq, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, _⟩ := hinv σ' ρ' γ' href
    obtain ⟨hA0r, _, _, hp1'⟩ := interp_path_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, _, _, hp2'⟩ := interp_path_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    have hAd0' : interp σ' (A.dinst .zero) ρ' γ' = interp σ' A (extI ρ' .a) γ' := by
      rw [interp_dinst, show I.zero.eval ρ' = .zero from rfl, hA0r]
    exact ⟨(pathC_inj (hp1.symm.trans (hi1.trans hp1'))).2.1,
      (pathC_inj (hp2.symm.trans (hi2.trans hp2'))).2.1,
      by rw [hAd0, hAd0']; exact (pathC_inj (hp1.symm.trans (hi1.trans hp1'))).1⟩
  | .pathInjRight (A := A) hP => by
    have ih := sound_eq hU hP
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨_, hA1, hATy, hp1⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, _, _, hp2⟩ := interp_path_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    obtain ⟨hAeq, _, hbeq⟩ := pathC_inj (hp1.symm.trans (heq.trans hp2))
    have hAd1 : interp σ (A.dinst .one) ρ γ = interp σ A (extI ρ .a) γ := by
      rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
    refine ⟨hAd1.symm ▸ hATy, by rw [hAd1]; exact (WF_path_inv (hp1 ▸ hwf1)).2.2,
      by rw [hAd1, hAeq]; exact (WF_path_inv (hp2 ▸ hwf2)).2.2, hbeq, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, _⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hA1r, _, hp1'⟩ := interp_path_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, _, _, hp2'⟩ := interp_path_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    have hAd1' : interp σ' (A.dinst .one) ρ' γ' = interp σ' A (extI ρ' .a) γ' := by
      rw [interp_dinst, show I.one.eval ρ' = .one from rfl, hA1r]
    exact ⟨(pathC_inj (hp1.symm.trans (hi1.trans hp1'))).2.2,
      (pathC_inj (hp2.symm.trans (hi2.trans hp2'))).2.2,
      by rw [hAd1, hAd1']; exact (pathC_inj (hp1.symm.trans (hi1.trans hp1'))).1⟩
  | .ipiInj (r := r) hI _ => by
    have ih := sound_eq hU hI
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨hA0, hA1, _, hi1⟩ := interp_ipi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨hA0', hA1', _, hi2⟩ := interp_ipi_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    have hAr := const_line_dinst (r := r) hρ hA0 hA1
    have hAr' := const_line_dinst (r := r) hρ hA0' hA1'
    have hAeq := ipiC_inj (hi1.symm.trans (heq.trans hi2))
    refine ⟨hU', by rw [hUe, hAr]; exact WF_mem_univC hl (WF_ipi_inv (hi1 ▸ hwf1)),
      by rw [hUe, hAr']; exact WF_mem_univC hl (WF_ipi_inv (hi2 ▸ hwf2)),
      by rw [hAr, hAr', hAeq], fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hr1, hr2, hUi⟩ := hinv σ' ρ' γ' href
    obtain ⟨hA0r, hA1r, _, hi1'⟩ := interp_ipi_inv (hr1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨hA0r', hA1r', _, hi2'⟩ := interp_ipi_inv (hr2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    exact ⟨by rw [hAr, const_line_dinst (r := r) href.2.2.1.2.1 hA0r hA1r]; exact ipiC_inj (hi1.symm.trans (hr1.trans hi1')),
      by rw [hAr', const_line_dinst (r := r) href.2.2.1.2.1 hA0r' hA1r']; exact ipiC_inj (hi2.symm.trans (hr2.trans hi2')), hUi⟩
  | .idInjDom hI => by
    have ih := sound_eq hU hI
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨_, hid1⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hid2⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    refine ⟨hU', by rw [hUe]; exact WF_mem_univC hl (WF_idTy_inv (hid1 ▸ hwf1)).1,
      by rw [hUe]; exact WF_mem_univC hl (WF_idTy_inv (hid2 ▸ hwf2)).1,
      (idC_inj (hid1.symm.trans (heq.trans hid2))).1, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, hUi⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hid1'⟩ := interp_idTy_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hid2'⟩ := interp_idTy_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    exact ⟨(idC_inj (hid1.symm.trans (hi1.trans hid1'))).1, (idC_inj (hid2.symm.trans (hi2.trans hid2'))).1, hUi⟩
  | .idInjLeft hI => by
    have ih := sound_eq hU hI
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨hATy, hid1⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hid2⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    obtain ⟨hAeq, haeq, _⟩ := idC_inj (hid1.symm.trans (heq.trans hid2))
    refine ⟨hATy, (WF_idTy_inv (hid1 ▸ hwf1)).2.1, hAeq ▸ (WF_idTy_inv (hid2 ▸ hwf2)).2.1, haeq,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, _⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hid1'⟩ := interp_idTy_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hid2'⟩ := interp_idTy_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    exact ⟨(idC_inj (hid1.symm.trans (hi1.trans hid1'))).2.1,
      (idC_inj (hid2.symm.trans (hi2.trans hid2'))).2.1,
      (idC_inj (hid1.symm.trans (hi1.trans hid1'))).1⟩
  | .idInjRight hI => by
    have ih := sound_eq hU hI
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hm1, hm2, heq, hinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hm1 hm2
    have hwf1 := WF_of_mem_univC hm1
    have hwf2 := WF_of_mem_univC hm2
    obtain ⟨hATy, hid1⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hid2⟩ := interp_idTy_inv (TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    obtain ⟨hAeq, _, hbeq⟩ := idC_inj (hid1.symm.trans (heq.trans hid2))
    refine ⟨hATy, (WF_idTy_inv (hid1 ▸ hwf1)).2.2, hAeq ▸ (WF_idTy_inv (hid2 ▸ hwf2)).2.2, hbeq,
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hi1, hi2, _⟩ := hinv σ' ρ' γ' href
    obtain ⟨_, hid1'⟩ := interp_idTy_inv (hi1 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf1))
    obtain ⟨_, hid2'⟩ := interp_idTy_inv (hi2 ▸ TyCode_ne_empty (TyCode_of_WF (le_five hl) hwf2))
    exact ⟨(idC_inj (hid1.symm.trans (hi1.trans hid1'))).2.2,
      (idC_inj (hid2.symm.trans (hi2.trans hid2'))).2.2,
      (idC_inj (hid1.symm.trans (hi1.trans hid1'))).1⟩
  /- no-confusion -/
  | .noConf hcl hXY ht _ => by
    have ihXY := sound_eq hU hXY
    have iht := sound_ty hU ht
    refine ⟨iht.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hXm, _, hEq, _⟩ := ihXY.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hXm
    exact False.elim (headClash_absurd hcl (TyCode_of_mem_univC hl hXm) hEq)
  /- β, η, endpoints, systems, Kan -/
  | .piBeta (A := A) (a := a) hred => by
    have ih := sound_ty hU hred
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    have hne := TyCode_mem_ne_empty hT hm
    dsimp only [interp] at hne ⊢
    by_cases hATy : TyCode (interp σ A ρ γ)
    · rw [if_pos hATy] at hne ⊢
      by_cases ha : interp σ a ρ γ ∈ El (interp σ A ρ γ)
      · rw [appVal_lamVal ha, interp_inst]
      · rw [appVal_lamVal_not_mem ha] at hne; exact absurd rfl hne
    · rw [if_neg hATy, appVal_empty] at hne; exact absurd rfl hne
  | .piEta hf => by
    have ih := sound_ty hU hf
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hpiTy, hfm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hATy, hpiEq⟩ := interp_pi_inv (TyCode_ne_empty hpiTy)
    rw [hpiEq, mem_El_piC] at hfm
    obtain ⟨_, _, hfeq⟩ := hfm
    simp only [interp, if_pos hATy, interp_shift, extE]
    rw [hfeq]
    exact lamVal_congr fun x hx => (appVal_lamVal hx).symm
  | .fstBeta hred => by
    refine semEq_of_eq_left (sound_ty hU hred) fun _ _ _ _ _ _ _ => ?_
    simp only [interp, fstVal_pairVal]
  | .sndBeta hred => by
    refine semEq_of_eq_left (sound_ty hU hred) fun _ _ _ _ _ _ _ => ?_
    simp only [interp, sndVal_pairVal]
  | .sigmaEta hp => by
    have ih := sound_ty hU hp
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hsgTy, hpm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hsgEq⟩ := interp_sigma_inv (TyCode_ne_empty hsgTy)
    rw [hsgEq, mem_El_sigmaC] at hpm
    obtain ⟨_, _, _, _, hpeq⟩ := hpm
    simp only [interp, hpeq, fstVal_pairVal, sndVal_pairVal]
  | .pathBeta (t := t) hred => by
    have ih := sound_ty hU hred
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨h0, h1, hpl⟩ := interp_plam_inv (TyCode_mem_ne_empty hT hm)
    change interp σ (.plam t) ρ γ = _
    rw [hpl, const_line_dinst hρ h0 h1]
  | .pathEta hp => by
    refine semEq_of_eq_left (sound_ty hU hp) fun _ _ _ _ _ _ _ => ?_
    simp only [interp, interp_dshift, and_self, ite_true]
  | .ipiEta hp => by
    refine semEq_of_eq_left (sound_ty hU hp) fun _ _ _ _ _ _ _ => ?_
    simp only [interp, interp_dshift, and_self, ite_true]
  | .pathZero (A := A) hp => by
    have ih := sound_ty hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hpm, hpinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hA0, _, hATy, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    rw [hPEq, mem_El_pathC] at hpm
    have hAd0 : interp σ (A.dinst .zero) ρ γ = interp σ A (extI ρ .a) γ := by
      rw [interp_dinst, show I.zero.eval ρ = .zero from rfl, hA0]
    refine ⟨hAd0.symm ▸ hATy, by simp only [interp, hAd0]; exact hpm.1,
      by rw [hAd0, ← hpm.2.1]; exact hpm.1, hpm.2.1, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpi, hPi⟩ := hpinv σ' ρ' γ' href
    obtain ⟨hA0', _, _, hPEq'⟩ := interp_path_inv (hPi ▸ TyCode_ne_empty hPTy)
    obtain ⟨hAi, hai, _⟩ := pathC_inj (hPEq.symm.trans (hPi.trans hPEq'))
    have hAd0' : interp σ' (A.dinst .zero) ρ' γ' = interp σ' A (extI ρ' .a) γ' := by
      rw [interp_dinst, show I.zero.eval ρ' = .zero from rfl, hA0']
    exact ⟨hpi, hai, by rw [hAd0, hAd0', hAi]⟩
  | .pathOne (A := A) hp => by
    have ih := sound_ty hU hp
    refine ⟨ih.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hPTy, hpm, hpinv⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hA1, hATy, hPEq⟩ := interp_path_inv (TyCode_ne_empty hPTy)
    rw [hPEq, mem_El_pathC] at hpm
    have hAd1 : interp σ (A.dinst .one) ρ γ = interp σ A (extI ρ .a) γ := by
      rw [interp_dinst, show I.one.eval ρ = .one from rfl, hA1]
    refine ⟨hAd1.symm ▸ hATy, by simp only [interp, hAd1]; exact hpm.1,
      by rw [hAd1, ← hpm.2.2]; exact hpm.1, hpm.2.2, fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hpi, hPi⟩ := hpinv σ' ρ' γ' href
    obtain ⟨_, hA1', _, hPEq'⟩ := interp_path_inv (hPi ▸ TyCode_ne_empty hPTy)
    obtain ⟨hAi, _, hbi⟩ := pathC_inj (hPEq.symm.trans (hPi.trans hPEq'))
    have hAd1' : interp σ' (A.dinst .one) ρ' γ' = interp σ' A (extI ρ' .a) γ' := by
      rw [interp_dinst, show I.one.eval ρ' = .one from rfl, hA1']
    exact ⟨hpi, hbi, by rw [hAd1, hAd1', hAi]⟩
  | .splitL (ψ := ψ) hφ hsp => by
    have ih := sound_ty hU hsp
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    have hne := TyCode_mem_ne_empty hT hm
    have hφ1 := entails_iff.1 hφ ρ hρ hΦ
    dsimp only [interp] at hne ⊢
    by_cases hψ1 : ψ.eval ρ = .one
    · rw [if_pos ⟨hφ1, hψ1⟩] at hne ⊢
      split at hne
      · next htu => rw [if_pos htu]
      · exact absurd rfl hne
    · rw [if_neg (fun h => hψ1 h.2), if_pos hφ1]
  | .splitR (φ := φ) hψ hsp => by
    have ih := sound_ty hU hsp
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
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
    have ih := sound_ty hU htr
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .hcompFace hφ hhc => by
    have ih := sound_ty hU hhc
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, htube, hEq⟩ := interp_hcomp_inv (TyCode_mem_ne_empty hT hm)
    have hφ1 := entails_iff.1 hφ ρ hρ hΦ
    rw [hEq, interp_dinst, show I.one.eval ρ = .one from rfl, (htube hφ1).2.2]
  | .transpU htr => by
    have ih := sound_ty hU htr
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .transpPi htr => by exact sound_transpPi (sound_ty hU htr)
  | .transpSigma htr => by exact sound_transpSigma (sound_ty hU htr)
  | .transpPath htr => by exact sound_transpPath (sound_ty hU htr)
  | .transpIPi htr => by exact sound_transpIPi (sound_ty hU htr)
  | .hcompIPi hhc => by exact sound_hcompIPi (sound_ty hU hhc)
  | .hcompPi hhc => by exact sound_hcompPi (sound_ty hU hhc)
  | .hcompSigma hhc => by exact sound_hcompSigma (sound_ty hU hhc)
  | .hcompPath hhc => by exact sound_hcompPath (sound_ty hU hhc)
  /- natural numbers -/
  | .natAdd hx hy => by
    have ihx := sound_eq hU hx
    have ihy := sound_eq hU hy
    refine ⟨ihx.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, _, hxeq, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, _, hyeq, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨TyCode_of_WF (by decide) (WF_nat 0),
      by simp only [interp, mem_El_natC]; exact ⟨_, rfl⟩,
      by simp only [interp, mem_El_natC]; exact ⟨_, rfl⟩,
      by simp only [interp, hxeq, hyeq],
      fun σ' ρ' γ' href =>
        ⟨by simp only [interp, (hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1],
         by simp only [interp, (hxinv σ' ρ' γ' href).2.1, (hyinv σ' ρ' γ' href).2.1], rfl⟩⟩
  | .natMul hx hy => by
    have ihx := sound_eq hU hx
    have ihy := sound_eq hU hy
    refine ⟨ihx.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, _, hxeq, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, _, hyeq, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨TyCode_of_WF (by decide) (WF_nat 0),
      by simp only [interp, mem_El_natC]; exact ⟨_, rfl⟩,
      by simp only [interp, mem_El_natC]; exact ⟨_, rfl⟩,
      by simp only [interp, hxeq, hyeq],
      fun σ' ρ' γ' href =>
        ⟨by simp only [interp, (hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1],
         by simp only [interp, (hxinv σ' ρ' γ' href).2.1, (hyinv σ' ρ' γ' href).2.1], rfl⟩⟩
  | .natConv (x := x) (y := y) conv hconv hx hy hsame => by
    have ihx := sound_ty hU hx
    have ihy := sound_ty hU hy
    refine ⟨ihx.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hN, hxm, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hym, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    have hResp : Respects conv (tmNatVal σ ρ γ) := fun a b hab => by
      have heq := (sound_eq hU (hconv a b hab)).2 σ ρ γ hσ hρ hΦ hγ |>.2.2.2.1
      unfold tmNatVal; rw [heq]
    have hval := sameNumber_eq hResp hsame
    rw [toNum_value, toNum_value] at hval
    have heq : interp σ x ρ γ = interp σ y ρ γ := by
      rw [← natVal_tmNatVal hxm, ← natVal_tmNatVal hym, hval]
    exact ⟨hN, hxm, hym, heq, fun σ' ρ' γ' href => ⟨(hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1, rfl⟩⟩
  | .natElim hP hz hs hn => by
    have ihP := sound_eq hU hP
    have ihz := sound_eq hU hz
    have ihs := sound_eq hU hs
    have ihn := sound_eq hU hn
    have ih := semTy_natElim (semTy_of_semEq_left ihP) (semTy_of_semEq_left ihz)
      (semTy_of_semEq_left ihs) (semTy_of_semEq_left ihn)
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    simp only [interp, (ihz.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1,
      (ihs.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1, (ihn.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1]
  | .natElimZero hred => by
    refine semEq_of_eq_left (sound_ty hU hred) fun _ _ _ _ _ _ _ => ?_
    simp only [interp, natDecode_natVal, natElimVal]
  | .natElimSucc hn hred => by
    have ihn := sound_ty hU hn
    refine semEq_of_eq_left (sound_ty hU hred) fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨_, hnm, _⟩ := ihn.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨k, hkeq⟩ := mem_El_natC.1 hnm
    simp only [interp, hkeq, natDecode_natVal, natElimVal]
  | .natElimLitSucc hred => by
    refine semEq_of_eq_left (sound_ty hU hred) fun _ _ _ _ _ _ _ => ?_
    simp only [interp, natDecode_natVal, natElimVal]
  | .transpNat htr => by
    have ih := sound_ty hU htr
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .hcompNat hhc => by
    have ih := sound_ty hU hhc
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_hcomp_inv (TyCode_mem_ne_empty hT hm)).2.2.2
  /- orders -/
  | .le hx hy => by
    have ihx := sound_eq hU hx
    have ihy := sound_eq hU hy
    refine ⟨ihx.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨_, _, _, hxeq, hxinv⟩ := ihx.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, _, hyeq, hyinv⟩ := ihy.2 σ ρ γ hσ hρ hΦ hγ
    exact ⟨by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
              exact TyCode_univ0,
      by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
         exact WF_mem_univC (by decide) (WF_le 0 _ _),
      by simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true]
         exact WF_mem_univC (by decide) (WF_le 0 _ _),
      by simp only [interp, hxeq, hyeq],
      fun σ' ρ' γ' href =>
        ⟨by simp only [interp, (hxinv σ' ρ' γ' href).1, (hyinv σ' ρ' γ' href).1],
         by simp only [interp, (hxinv σ' ρ' γ' href).2.1, (hyinv σ' ρ' γ' href).2.1], rfl⟩⟩
  | .leIrr hp hq => by
    have ihp := sound_ty hU hp
    have ihq := sound_ty hU hq
    refine ⟨ihp.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hL, hpm, hpinv⟩ := ihp.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hqm, hqinv⟩ := ihq.2 σ ρ γ hσ hρ hΦ hγ
    have hp1 := (mem_El_leC.1 hpm).1
    have hq1 := (mem_El_leC.1 hqm).1
    exact ⟨hL, hpm, hqm, hp1.trans hq1.symm,
      fun σ' ρ' γ' href => ⟨(hpinv σ' ρ' γ' href).1, (hqinv σ' ρ' γ' href).1, (hpinv σ' ρ' γ' href).2⟩⟩
  | .transpLe htr => by
    have ih := sound_ty hU htr
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .hcompLe hhc => by
    have ih := sound_ty hU hhc
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_hcomp_inv (TyCode_mem_ne_empty hT hm)).2.2.2
  /- bool and u32 -/
  | .boolElim hP ht hf hb => by
    have ihP := sound_eq hU hP
    have iht := sound_eq hU ht
    have ihf := sound_eq hU hf
    have ihb := sound_eq hU hb
    have ih := semTy_boolElim (semTy_of_semEq_left ihP) (semTy_of_semEq_left iht)
      (semTy_of_semEq_left ihf) (semTy_of_semEq_left ihb)
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    simp only [interp, (iht.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1,
      (ihf.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1, (ihb.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1]
  | .boolElimTrue hred => by
    refine semEq_of_eq_left (sound_ty hU hred) fun _ _ _ _ _ _ _ => ?_
    simp only [interp, ite_true]
  | .boolElimFalse hred => by
    refine semEq_of_eq_left (sound_ty hU hred) fun _ _ _ _ _ _ _ => ?_
    have hne : boolVal false ≠ boolVal true := fun h => by cases boolVal_inj h
    simp only [interp, if_neg hne, ite_true]
  | .transpBool htr => by
    have ih := sound_ty hU htr
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .hcompBool hhc => by
    have ih := sound_ty hU hhc
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_hcomp_inv (TyCode_mem_ne_empty hT hm)).2.2.2
  | .transpU32 htr => by
    have ih := sound_ty hU htr
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .hcompU32 hhc => by
    have ih := sound_ty hU hhc
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_hcomp_inv (TyCode_mem_ne_empty hT hm)).2.2.2
  /- identity types -/
  | .idTy hA ha hb => by
    have ihA := sound_eq hU hA
    have iha := sound_eq hU ha
    have ihb := sound_eq hU hb
    refine ⟨ihA.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨hU', hAm, hAm', hAeq, hAinv⟩ := ihA.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hl, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hAm hAm'
    have hATy := TyCode_of_mem_univC hl hAm
    have hATy' := TyCode_of_mem_univC hl hAm'
    obtain ⟨_, ham, ham', haeq, hainv⟩ := iha.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hbm, hbm', hbeq, hbinv⟩ := ihb.2 σ ρ γ hσ hρ hΦ hγ
    refine ⟨hU',
      by simp only [interp, if_pos hATy, if_pos hl]; exact WF_mem_univC hl (WF_idTy (WF_of_mem_univC hAm) ham hbm),
      by simp only [interp, if_pos hATy', if_pos hl]; exact WF_mem_univC hl (WF_idTy (WF_of_mem_univC hAm') (hAeq ▸ ham') (hAeq ▸ hbm')),
      by dsimp only [interp]; rw [if_pos hATy, if_pos hATy', hAeq, haeq, hbeq],
      fun σ' ρ' γ' href => ?_⟩
    obtain ⟨hAi, hAi', hUi⟩ := hAinv σ' ρ' γ' href
    exact ⟨by dsimp only [interp]; rw [if_pos hATy, if_pos (hAi ▸ hATy), hAi, (hainv σ' ρ' γ' href).1, (hbinv σ' ρ' γ' href).1],
      by dsimp only [interp]; rw [if_pos hATy', if_pos (hAi' ▸ hATy'), hAi', (hainv σ' ρ' γ' href).2.1, (hbinv σ' ρ' γ' href).2.1], hUi⟩
  | .idRefl hA ha => by
    have ihA := sound_eq hU hA
    have iha := sound_eq hU ha
    have ih := semTy_idRefl (semTy_of_semEq_left ihA) (semTy_of_semEq_left iha)
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    simp only [interp, (iha.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1]
  | .idElim hA _ hP hd hb hp => by
    have ihA := sound_eq hU hA
    have ihP := sound_eq hU hP
    have ihd := sound_eq hU hd
    have ihb := sound_eq hU hb
    have ihp := sound_eq hU hp
    have ih := semTy_idElim (semTy_of_semEq_left ihA) (semTy_of_semEq_left ihP)
      (semTy_of_semEq_left ihd) (semTy_of_semEq_left ihb) (semTy_of_semEq_left ihp)
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    exact (ihd.2 σ ρ γ hσ hρ hΦ hγ).2.2.2.1
  | .idBeta hred => by
    exact semEq_of_eq_left (sound_ty hU hred) fun _ _ _ _ _ _ _ => rfl
  | .transpId htr => by
    have ih := sound_ty hU htr
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .hcompId hhc => by
    have ih := sound_ty hU hhc
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_hcomp_inv (TyCode_mem_ne_empty hT hm)).2.2.2
  /- ordinary inductive types -/
  | .data (d := d) (ps := ps) (ps' := ps') hd hps => by
    have ihps := sound_eqTms hU hps
    obtain ⟨hlvl, hsem⟩ := hU _ _ hd
    refine ⟨ihps.1.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨ds, hσd, _, _, _, hds⟩ := hsem σ hσ
    obtain ⟨hpsMem, hpsInv⟩ := ihps.1.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hpsMem', hpsInv'⟩ := ihps.2.1.2 σ ρ γ hσ hρ hΦ hγ
    have hpsEq := ihps.2.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hpsVt, hspVt, _⟩ := hds ρ γ (interpList σ ps ρ γ) hρ hpsMem
    obtain ⟨hpsVt', hspVt', _⟩ := hds ρ γ (interpList σ ps' ρ γ) hρ hpsMem'
    have hdlt : d < S.length := (List.getElem?_eq_some_iff.1 hd).1
    refine ⟨by simp only [interp, if_pos hlvl]; exact TyCode_of_WF (succ_le_five hlvl) (WF_univ (Nat.lt_succ_self _)),
      by simp only [interp, hσd, if_pos hlvl]; exact WF_mem_univC hlvl (WF_data hpsVt (dataEl_mem_Vt hspVt) (empty_not_mem_dataEl _)),
      by simp only [interp, hσd, if_pos hlvl]; exact WF_mem_univC hlvl (WF_data hpsVt' (dataEl_mem_Vt hspVt') (empty_not_mem_dataEl _)),
      by simp only [interp, hσd, hpsEq],
      fun σ' ρ' γ' href => ?_⟩
    have hσd' : σ' d = some (.dataVal ds) := by rw [href.2.1 d hdlt, ← href.1 d hdlt, hσd]
    exact ⟨by simp only [interp, hσd, hσd', hpsInv σ' ρ' γ' href],
      by simp only [interp, hσd, hσd', hpsInv' σ' ρ' γ' href], rfl⟩
  | .ctor (d := d) (c := c) (cdecl := cdecl) (ps := ps) (ps' := ps') (nr := nr) (nr' := nr') (rs := rs) (rs' := rs') hd hc hps hnr hrs => by
    have ihps := sound_eqTms hU hps
    have ihnr := sound_eqTms hU hnr
    have ihrs := sound_eqRecArgs hU hrs
    obtain ⟨hlvl, hsem⟩ := hU _ _ hd
    refine ⟨ihps.1.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨ds, hσd, hnl, _, _, hds⟩ := hsem σ hσ
    obtain ⟨hpsMem, hpsInv⟩ := ihps.1.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hpsVt, hspVt, hspAt⟩ := hds ρ γ (interpList σ ps ρ γ) hρ hpsMem
    obtain ⟨hnrMem, hnrInv⟩ := ihnr.1.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨hrsLen, hrsMem, hrsInv⟩ := ihrs.1.2 σ ρ γ hσ hρ hΦ hγ
    rw [teleSet_instParams] at hnrMem
    obtain ⟨nr0, hnr'Len, hnr'Eq⟩ := teleSet_is_lists σ ρ _ _ _ hnrMem
    have hnrLen : (interpList σ nr ρ γ).length = cdecl.nonRec.length := by rw [listV_inj hnr'Eq]; exact hnr'Len
    have hnlc : ds.nonRecLen[c]? = some cdecl.nonRec.length := by rw [hnl, List.getElem?_map, hc]; rfl
    have hDTy : TyCode (interp σ (.data d ps) ρ γ) := by
      simp only [interp, hσd]
      exact TyCode_of_WF (le_five hlvl) (WF_data hpsVt (dataEl_mem_Vt hspVt) (empty_not_mem_dataEl _))
    have hctMem : interp σ (.ctor d c ps (nr.append rs)) ρ γ ∈ El (interp σ (.data d ps) ρ γ) := by
      simp only [interp, hσd, hnlc, El_dataC, interpList_append, List.take_left' hnrLen, List.drop_left' hnrLen]
      refine mem_dataEl_of_ctor (hspAt c cdecl hc) hnrMem hrsLen fun r hr => ?_
      simpa only [interp, hσd, El_dataC] using hrsMem r hr
    have heq : interp σ (.ctor d c ps (nr.append rs)) ρ γ = interp σ (.ctor d c ps' (nr'.append rs')) ρ γ := by
      simp only [interp, hσd, hnlc, interpList_append, ihnr.2.2 σ ρ γ hσ hρ hΦ hγ, ihrs.2.2 σ ρ γ hσ hρ hΦ hγ]
    have hdlt : d < S.length := (List.getElem?_eq_some_iff.1 hd).1
    refine ⟨hDTy, hctMem, heq ▸ hctMem, heq, fun σ' ρ' γ' href => ?_⟩
    have hσd' : σ' d = some (.dataVal ds) := by rw [href.2.1 d hdlt, ← href.1 d hdlt, hσd]
    exact ⟨by simp only [interp, hσd, hσd', hnlc, interpList_append, hnrInv σ' ρ' γ' href, hrsInv σ' ρ' γ' href],
      by simp only [interp, hσd, hσd', hnlc, interpList_append, ihnr.2.1.2 σ ρ γ hσ hρ hΦ hγ |>.2 σ' ρ' γ' href,
        ihrs.2.1.2 σ ρ γ hσ hρ hΦ hγ |>.2.2 σ' ρ' γ' href],
      by simp only [interp, hσd, hσd', hpsInv σ' ρ' γ' href]⟩
  | .dataElim (d := d) (ps := ps) (ps' := ps') (P := P) (P' := P') (ms := ms) (ms' := ms') (t := t) (t' := t') hd hps hP hms ht => by
    have ihps := sound_eqTms hU hps
    have ihP := sound_eq hU hP
    have ihms := sound_eqMethods hU hms
    have iht := sound_eq hU ht
    obtain ⟨_, hsem⟩ := hU _ _ hd
    refine ⟨ihps.1.1, fun σ ρ γ hσ hρ hΦ hγ => ?_⟩
    obtain ⟨ds, hσd, hnl, hspLen, hsl, hds⟩ := hsem σ hσ
    obtain ⟨hpsMem, hpsInv⟩ := ihps.1.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, _, hspAt⟩ := hds ρ γ (interpList σ ps ρ γ) hρ hpsMem
    obtain ⟨hPTy, hPm, _, _, hPinv⟩ := ihP.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hmsAt, hmsInv⟩ := ihms.1.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, htm, _, hteq, htinv⟩ := iht.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨_, hpiP⟩ := interp_pi_inv (TyCode_ne_empty hPTy)
    rw [hpiP, mem_El_piC] at hPm
    obtain ⟨fP, hfP, hPeq⟩ := hPm
    have hPappTy : TyCode (appVal (interp σ P ρ γ) (interp σ t ρ γ)) := by
      rw [hPeq, appVal_lamVal htm]
      have hBm := hfP _ htm
      have hBWF := (WF_pi_inv (hpiP ▸ hPTy)).2 _ htm
      obtain ⟨hl, hUe⟩ := interp_univ_inv hBWF
      rw [hUe] at hBm
      exact TyCode_of_mem_univC hl hBm
    have htmData : interp σ t ρ γ ∈ dataEl (ds.specOf (interpList σ ps ρ γ)) := by
      simpa only [interp, hσd, El_dataC] using htm
    obtain ⟨n, hn⟩ := mem_dataEl.1 htmData
    have helimMem : interp σ (.dataElim d ps P ms t) ρ γ ∈ El (interp σ (.app P t) ρ γ) := by
      simp only [interp, hσd]
      exact dataElimVal_mem_El hσd hnl (hsl _) hspAt (hspLen _) (fun c cdecl hc => by
        simpa only [Nat.zero_add] using hmsAt c cdecl hc) n _ hn
    have heq : interp σ (.dataElim d ps P ms t) ρ γ = interp σ (.dataElim d ps' P' ms' t') ρ γ := by
      simp only [interp, hσd, ihps.2.2 σ ρ γ hσ hρ hΦ hγ, ihms.2.2 σ ρ γ hσ hρ hΦ hγ, hteq]
    have hdlt : d < S.length := (List.getElem?_eq_some_iff.1 hd).1
    refine ⟨hPappTy, helimMem, heq ▸ helimMem, heq, fun σ' ρ' γ' href => ?_⟩
    have hσd' : σ' d = some (.dataVal ds) := by rw [href.2.1 d hdlt, ← href.1 d hdlt, hσd]
    exact ⟨by simp only [interp, hσd, hσd', hpsInv σ' ρ' γ' href, hmsInv σ' ρ' γ' href, (htinv σ' ρ' γ' href).1],
      by simp only [interp, hσd, hσd', ihps.2.1.2 σ ρ γ hσ hρ hΦ hγ |>.2 σ' ρ' γ' href,
        ihms.2.1.2 σ ρ γ hσ hρ hΦ hγ |>.2.2 σ' ρ' γ' href, (htinv σ' ρ' γ' href).2.1],
      by simp only [interp, (hPinv σ' ρ' γ' href).1, (htinv σ' ρ' γ' href).1]⟩
  | .dataBeta hd hc hmc hred => by
    have ih := sound_ty hU hred
    obtain ⟨_, hsem⟩ := hU _ _ hd
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    obtain ⟨ds, hσd, hnl, _, hsl, _⟩ := hsem σ hσ
    exact dataBeta_eq hσd hnl (hsl _) hc hmc (TyCode_mem_ne_empty hT hm)
  | .transpData htr => by
    have ih := sound_ty hU htr
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_transp_inv (TyCode_mem_ne_empty hT hm)).2.2.2.2
  | .hcompData hhc => by
    have ih := sound_ty hU hhc
    refine semEq_of_eq_left ih fun σ ρ γ hσ hρ hΦ hγ => ?_
    obtain ⟨hT, hm, _⟩ := ih.2 σ ρ γ hσ hρ hΦ hγ
    exact (interp_hcomp_inv (TyCode_mem_ne_empty hT hm)).2.2.2

end

/-! ## Soundness of telescopes and units -/

private theorem sound_tele {S : Sig} (hU : SemUnit S) {l : Nat} (hl : l ≤ maxLevel) :
    ∀ {Γ : Ctx} {Δ : List Tm}, WfTele S Γ Δ l →
      ∀ σ ρ γ, SigExtends (interpSig S) σ S.length → K3Asg ρ → EnvOK σ ρ Γ γ →
        teleSet σ ρ Δ γ ∈ Vt l ∧
        (∀ nr : List V, listV nr ∈ teleSet σ ρ Δ γ →
          (∀ x ∈ nr, x ∈ Vt l) ∧ EnvOK σ ρ (pushTele Γ Δ) (extList γ nr)) ∧
        (∀ σ' ρ' γ', StateRef S Γ σ ρ γ σ' ρ' γ' →
          teleSet σ ρ Δ γ = teleSet σ' ρ' Δ γ')
  | _, [], .nil _, _, _, _, _, _, hγ => by
    refine ⟨(Vt_level l).singleton_mem (Vt_level l).empty_mem, fun nr hnr => ?_, fun _ _ _ _ => rfl⟩
    have hnil := listV_inj (mem_teleSet_nil.1 hnr)
    subst hnil
    exact ⟨fun _ h => by simp at h, hγ⟩
  | Γ, T :: Δ, .cons hT hΔ, σ, ρ, γ, hσ, hρ, hγ => by
    have ihT := sound_ty hU hT
    obtain ⟨hU', hTm, hTinv⟩ := ihT.2 σ ρ γ hσ hρ rfl hγ
    obtain ⟨_, hUe⟩ := interp_univ_inv hU'
    rw [hUe] at hTm
    have hTwf := WF_of_mem_univC hTm
    have hElVt : El (interp σ T ρ γ) ∈ Vt l := El_mem_Vt hl hTwf
    let hStep := fun x (hx : x ∈ El (interp σ T ρ γ)) =>
      sound_tele hU hl hΔ σ ρ (extE γ x) hσ hρ ⟨hγ, hx⟩
    refine ⟨?_, fun nr hnr => ?_, fun σ' ρ' γ' href => ?_⟩
    · refine (Vt_level l).sUnion_mem ((Vt_level l).replace_mem hElVt fun x hx =>
        (Vt_level l).replace_mem (hStep x hx).1 fun rest hrest =>
          (Vt_level l).pair_mem (mem_Vt_of_mem_El hl hTwf hx)
            ((Vt_level l).trans_mem hrest (hStep x hx).1))
    · obtain ⟨x, hx, rest, hrest, heq⟩ := mem_teleSet_cons.1 hnr
      obtain ⟨nr', _, rfl⟩ := teleSet_is_lists σ ρ Δ (extE γ x) rest hrest
      have hnrEq : nr = x :: nr' := listV_inj heq
      subst hnrEq
      obtain ⟨hnr'Vt, hEnv⟩ := (hStep x hx).2.1 nr' hrest
      refine ⟨fun y hy => ?_, hEnv⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact mem_Vt_of_mem_El hl hTwf hx
      · exact hnr'Vt y hy
    · have hTeq := (hTinv σ' ρ' γ' href).1
      simp only [teleSet]
      apply ZF.ext; intro z
      simp only [ZF.mem_sUnion, ZF.mem_replace]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
        obtain ⟨rest, hrest, rfl⟩ := ZF.mem_replace.1 hz
        refine ⟨_, ⟨x, hTeq ▸ hx, rfl⟩, ZF.mem_replace.2 ⟨rest, ?_, rfl⟩⟩
        rw [← (hStep x hx).2.2 σ' ρ' (extE γ' x) (stateRef_extE href)]
        exact hrest
      · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
        obtain ⟨rest, hrest, rfl⟩ := ZF.mem_replace.1 hz
        have hx0 : x ∈ El (interp σ T ρ γ) := hTeq.symm ▸ hx
        refine ⟨_, ⟨x, hx0, rfl⟩, ZF.mem_replace.2 ⟨rest, ?_, rfl⟩⟩
        rw [(hStep x hx0).2.2 σ' ρ' (extE γ' x) (stateRef_extE href)]
        exact hrest

/-- Every well-formed F1 unit is semantically sound. -/
theorem sound_unit : ∀ {S : Sig}, WfUnit S → SemUnit S
  | _, .nil => fun _ _ h => by cases h
  | _, .snoc (S := S) (d := d) hS hd => by
    have ihU := sound_unit hS
    intro k decl hk
    by_cases hlt : k < S.length
    · rw [List.getElem?_append_left hlt] at hk
      have hOld := ihU k decl hk
      have hLift : ∀ σ, SigExtends (interpSig (S ++ [d])) σ (S ++ [d]).length →
          SigExtends (interpSig S) σ S.length := fun σ hσ =>
        sigExtends_trans (sigExtends_snoc S d) hσ (by simp)
      cases decl with
      | defDecl ty lvl body op =>
        obtain ⟨hlvl, hsem, hinv⟩ := hOld
        exact ⟨hlvl, fun σ ρ γ hσ hρ => hsem σ ρ γ (hLift σ hσ) hρ,
          fun σ ρ γ σ' ρ' γ' href =>
            hinv σ ρ γ σ' ρ' γ' ⟨hLift σ href.1, hLift σ' href.2.1, href.2.2.1, href.2.2.2⟩⟩
      | dataDecl dd =>
        obtain ⟨hlvl, hsem⟩ := hOld
        exact ⟨hlvl, fun σ hσ => hsem σ (hLift σ hσ)⟩
    · have hge : S.length ≤ k := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge] at hk
      have hkeq : k = S.length := by
        cases hsub : k - S.length with
        | zero => omega
        | succ m => rw [hsub] at hk; cases hk
      subst hkeq
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      have hLift : ∀ σ, SigExtends (interpSig (S ++ [d])) σ (S ++ [d]).length →
          SigExtends (interpSig S) σ S.length := fun σ hσ =>
        sigExtends_trans (sigExtends_snoc S d) hσ (by simp)
      have hAt : ∀ σ, SigExtends (interpSig (S ++ [d])) σ (S ++ [d]).length →
          σ S.length = extendSig (interpSig S) S.length d S.length := fun σ hσ => by
        rw [hσ S.length (by simp), interpSig_snoc]
      cases hd with
      | @defDecl _ _ body _ hlvl hty hbody =>
        have ihty := sound_ty ihU hty
        have ihbody := sound_ty ihU hbody
        refine ⟨hlvl, fun σ ρ γ hσ hρ => ?_, fun σ ρ γ σ' ρ' γ' href => ?_⟩
        · have hσS := hLift σ hσ
          obtain ⟨_, htym, _⟩ := ihty.2 σ ρ γ hσS hρ rfl trivial
          obtain ⟨_, hbodym, _⟩ := ihbody.2 σ ρ γ hσS hρ rfl trivial
          have hρ0 : K3Asg (fun _ => I.M4.a) := fun _ => (by decide : isK3 I.M4.a)
          have href0 : StateRef S [] (interpSig S) (fun _ => .a) (fun _ => ZF.empty) σ ρ γ :=
            ⟨sigExtends_refl _ _, hσS, ⟨hρ0, hρ, fun _ => .inr rfl⟩, trivial⟩
          have hbeq := (ihbody.2 (interpSig S) (fun _ => .a) (fun _ => ZF.empty)
            (sigExtends_refl _ _) hρ0 rfl trivial).2.2 σ ρ γ href0 |>.1
          have hσk : σ S.length = some (.defVal (interp σ body ρ γ)) := by
            rw [hAt σ hσ]; unfold extendSig; rw [if_pos rfl]; dsimp only; rw [hbeq]
          simp only [interp, if_pos hlvl] at htym
          exact ⟨htym, hbodym, hσk⟩
        · have hst : StateRef S [] σ ρ γ σ' ρ' γ' :=
            ⟨hLift σ href.1, hLift σ' href.2.1, href.2.2.1, trivial⟩
          exact ⟨(ihty.2 σ ρ γ (hLift σ href.1) href.2.2.1.1 rfl trivial).2.2 σ' ρ' γ' hst |>.1,
            (ihbody.2 σ ρ γ (hLift σ href.1) href.2.2.1.1 rfl trivial).2.2 σ' ρ' γ' hst |>.1⟩
      | @dataDecl dd hdd =>
        refine ⟨hdd.level_le, fun σ hσ => ?_⟩
        refine ⟨dataSemOf (interpSig S) dd, ?_, rfl, fun _ => by simp [dataSemOf],
          specLists_dataSemOf (interpSig S) dd, fun ρ γ ps hρ hps => ?_⟩
        · rw [hAt σ hσ]; unfold extendSig; rw [if_pos rfl]
        · have hσS := hLift σ hσ
          have hρ0 : K3Asg (fun _ => I.M4.a) := fun _ => (by decide : isK3 I.M4.a)
          have href0 : StateRef S [] (interpSig S) (fun _ => .a) (fun _ => ZF.empty) σ ρ γ :=
            ⟨sigExtends_refl _ _, hσS, ⟨hρ0, hρ, fun _ => .inr rfl⟩, trivial⟩
          have hpar := sound_tele ihU hdd.level_le hdd.params_wf
            (interpSig S) (fun _ => .a) (fun _ => ZF.empty) (sigExtends_refl _ _) hρ0 trivial
          have hparEq := hpar.2.2 σ ρ γ href0
          have hps0 : listV ps ∈ teleSet (interpSig S) (fun _ => .a) dd.params (fun _ => ZF.empty) := by
            rwa [hparEq]
          obtain ⟨hpsVt, hEnv0⟩ := hpar.2.1 ps hps0
          have hEnvEq : EnvEq (pushTele [] dd.params) (extList (fun _ => ZF.empty) ps) (extList γ ps) := by
            have hlen : (pushTele [] dd.params).length = ps.length := by
              have hpush : ∀ Γ Δ, (pushTele Γ Δ).length = Γ.length + Δ.length := by
                intro Γ Δ; induction Δ generalizing Γ with
                | nil => simp [pushTele]
                | cons _ _ ih => simp [pushTele, ih]; omega
              obtain ⟨ps', hps'Len, hps'Eq⟩ := teleSet_is_lists _ _ _ _ _ hps0
              rw [hpush, List.length_nil, Nat.zero_add, ← hps'Len, listV_inj hps'Eq]
            have hgen : ∀ (Γ : Ctx) (γ₁ γ₂ : Nat → V),
                (∀ i < Γ.length, γ₁ i = γ₂ i) → EnvEq Γ γ₁ γ₂ := by
              intro Γ; induction Γ with
              | nil => intros; trivial
              | cons _ Γ ih =>
                intro γ₁ γ₂ h
                exact ⟨h 0 (by simp), ih _ _ fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩
            refine hgen _ _ _ fun i hi => ?_
            rw [extList_lookup, extList_lookup]
            have hilt : i < ps.reverse.length := by rw [List.length_reverse]; omega
            rw [List.getElem?_eq_getElem hilt]
          have hstCtor : StateRef S (pushTele [] dd.params)
              (interpSig S) (fun _ => .a) (extList (fun _ => ZF.empty) ps)
              σ ρ (extList γ ps) :=
            ⟨sigExtends_refl _ _, hσS, ⟨hρ0, hρ, fun _ => .inr rfl⟩, hEnvEq⟩
          refine ⟨hpsVt, fun p hp => ?_, fun c cdecl hc => ?_⟩
          · simp only [dataSemOf, List.mem_map] at hp
            obtain ⟨cdecl, hcdecl, rfl⟩ := hp
            exact (sound_tele ihU hdd.level_le (hdd.ctors_wf cdecl hcdecl)
              (interpSig S) (fun _ => .a) (extList (fun _ => ZF.empty) ps)
              (sigExtends_refl _ _) hρ0 hEnv0).1
          · simp only [dataSemOf, List.getElem?_map, hc, Option.map_some, Option.some.injEq, Prod.mk.injEq]
            refine ⟨?_, trivial⟩
            exact (sound_tele ihU hdd.level_le (hdd.ctors_wf cdecl (List.mem_of_getElem? hc))
              (interpSig S) (fun _ => .a) (extList (fun _ => ZF.empty) ps)
              (sigExtends_refl _ _) hρ0 hEnv0).2.2 σ ρ (extList γ ps) hstCtor

/-! ## Consistency of F1 (T1) -/

/-- No closed term in a well-formed F1 unit proves `1 ≤ 0` (the empty type of Lyren). -/
theorem consistent_le {S : Sig} (hS : WfUnit S) (t : Tm) :
    ¬ HasTy S 0 .one [] t (.le (.natLit 1) (.natLit 0)) := by
  intro ht
  have ih := sound_ty (sound_unit hS) ht
  obtain ⟨_, hmem, _⟩ := ih.2 (interpSig S) (fun _ => .a) (fun _ => ZF.empty)
    (sigExtends_refl _ _) (fun _ => (by decide : isK3 I.M4.a)) rfl trivial
  simp only [interp, natDecode_natVal, mem_El_leC] at hmem
  omega

/-- No closed term in a well-formed F1 unit has type `(A : U₀) → A`. -/
theorem consistent_all {S : Sig} (hS : WfUnit S) (t : Tm) :
    ¬ HasTy S 0 .one [] t (.pi (.univ 0) (.var 0)) := by
  intro ht
  have ih := sound_ty (sound_unit hS) ht
  let ρ : Nat → I.M4 := fun _ => .a
  let γ : Nat → V := fun _ => ZF.empty
  obtain ⟨_, hmem, _⟩ := ih.2 (interpSig S) ρ γ (sigExtends_refl _ _) (fun _ => (by decide : isK3 I.M4.a)) rfl trivial
  have hpi : interp (interpSig S) (.pi (.univ 0) (.var 0)) ρ γ = piC (univC 0) (fun x => x) := by
    simp only [interp, show (0 : Nat) ≤ maxLevel from by decide, ite_true, if_pos TyCode_univ0, extE]
  rw [hpi, mem_El_piC] at hmem
  obtain ⟨f, hf, _⟩ := hmem
  have hempty := hf emptyC (WF_mem_univC (by decide) (WF_empty 0))
  rw [El_emptyC] at hempty
  exact ZF.not_mem_empty _ hempty

/-- No closed term in a well-formed F1 unit inhabits an empty inductive type. -/
theorem consistent_empty {S : Sig} (hS : WfUnit S) {d : Nat}
    (hd : S[d]? = some (.dataDecl emptyDataDecl)) (t : Tm) :
    ¬ HasTy S 0 .one [] t (.data d .tnil) := by
  intro ht
  have hU := sound_unit hS
  have ih := sound_ty hU ht
  obtain ⟨_, hmem, _⟩ := ih.2 (interpSig S) (fun _ => .a) (fun _ => ZF.empty)
    (sigExtends_refl _ _) (fun _ => (by decide : isK3 I.M4.a)) rfl trivial
  obtain ⟨_, hsem⟩ := hU d (.dataDecl emptyDataDecl) hd
  obtain ⟨ds, hσd, _, hlen, _, _⟩ := hsem (interpSig S) (sigExtends_refl _ _)
  simp only [interp, hσd, El_dataC, interpList] at hmem
  obtain ⟨n, hn⟩ := mem_dataEl.1 hmem
  cases n with
  | zero => exact ZF.not_mem_empty _ hn
  | succ n =>
    obtain ⟨c, _, _, hc, _⟩ := mem_unionCtors.1 hn
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    have h0 : (ds.specOf []).length = 0 := hlen []
    omega

end LyrenSoundness.F1
