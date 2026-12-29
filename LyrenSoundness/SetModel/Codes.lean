import LyrenSoundness.SetModel.Sets

/-!
# Values and intensional type codes

Values in the set model are plain sets in `V = ZF.{5}`, without stages or Kan graphs.
Functions, pairs, and type codes carry distinct tags, so `ZF.empty` belongs to no type
and type formers are injective and mutually disjoint.
-/

namespace LyrenSoundness.SetModel

attribute [local instance] Classical.propDecidable

/-! ## Value constructors and eliminators -/

noncomputable def tagLam : V := ZF.natV 0
noncomputable def tagPair : V := ZF.natV 1
noncomputable def tagEmpty : V := ZF.natV 2
noncomputable def tagPi : V := ZF.natV 3
noncomputable def tagSigma : V := ZF.natV 4
noncomputable def tagPath : V := ZF.natV 5
noncomputable def tagIPi : V := ZF.natV 6
noncomputable def tagUniv : V := ZF.natV 7

/-- Function value over domain `D`. -/
noncomputable def lamVal (D : V) (f : V → V) : V := ZF.lamV tagLam D f

/-- Apply a function value to an argument (returns `ZF.empty` on invalid calls). -/
noncomputable def appVal (g x : V) : V :=
  if h : ∃ gr, g = ZF.pair tagLam gr then ZF.lookup (Classical.choose h) x else ZF.empty

theorem appVal_lamVal {D : V} {f : V → V} {x : V} (hx : x ∈ D) :
    appVal (lamVal D f) x = f x := by
  have h : ∃ gr, lamVal D f = ZF.pair tagLam gr := ⟨ZF.graph D f, rfl⟩
  unfold appVal
  rw [dif_pos h]
  have hgr : Classical.choose h = ZF.graph D f := (ZF.pair_inj (Classical.choose_spec h)).2.symm
  rw [hgr, ZF.lookup_graph hx]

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

theorem lamVal_congr {D : V} {f g : V → V} (h : ∀ x ∈ D, f x = g x) :
    lamVal D f = lamVal D g :=
  congrArg (ZF.pair tagLam) (ZF.graph_congr h)

/-- Pair value `(a, b)`. -/
noncomputable def pairVal (a b : V) : V := ZF.pairV tagPair a b

/-- First projection of a pair value. -/
noncomputable def fstVal (p : V) : V := ZF.fst (ZF.snd p)

/-- Second projection of a pair value. -/
noncomputable def sndVal (p : V) : V := ZF.snd (ZF.snd p)

theorem fstVal_pairVal (a b : V) : fstVal (pairVal a b) = a := by
  simp [fstVal, pairVal, ZF.pairV, ZF.snd_pair, ZF.fst_pair]

theorem sndVal_pairVal (a b : V) : sndVal (pairVal a b) = b := by
  simp [sndVal, pairVal, ZF.pairV, ZF.snd_pair]

/-! ## Type codes -/

/-- The element set of a code `c = pair shape elSet`. -/
noncomputable def El (c : V) : V := ZF.snd c

/-- The shape tag of a code `c = pair (pair tag payload) elSet`. -/
noncomputable def codeTag (c : V) : V := ZF.fst (ZF.fst c)

/-- Code of the empty type (no elements). -/
noncomputable def emptyC : V := ZF.pair (ZF.pair tagEmpty ZF.empty) ZF.empty

/-- Code of a dependent function type `Π (x : A), B x`. -/
noncomputable def piC (A : V) (B : V → V) : V :=
  ZF.pair (ZF.pair tagPi (ZF.pair A (ZF.graph (El A) B)))
    (ZF.piEl tagLam (El A) (fun x => El (B x)))

/-- Code of a dependent pair type `Σ (x : A), B x`. -/
noncomputable def sigmaC (A : V) (B : V → V) : V :=
  ZF.pair (ZF.pair tagSigma (ZF.pair A (ZF.graph (El A) B)))
    (ZF.sigmaEl tagPair (El A) (fun x => El (B x)))

/-- Code of a path type `PathP A a b`: elements of `A` equal to both `a` and `b`. -/
noncomputable def pathC (A a b : V) : V :=
  ZF.pair (ZF.pair tagPath (ZF.pair A (ZF.pair a b)))
    (ZF.sep (fun x => x = a ∧ x = b) (El A))

/-- Code of an interval function type `(i : I) → A`: elements of `A`. -/
noncomputable def ipiC (A : V) : V :=
  ZF.pair (ZF.pair tagIPi A) (El A)

theorem El_emptyC : El emptyC = ZF.empty := ZF.snd_pair _ _
theorem El_piC (A : V) (B : V → V) :
    El (piC A B) = ZF.piEl tagLam (El A) (fun x => El (B x)) := ZF.snd_pair _ _
theorem El_sigmaC (A : V) (B : V → V) :
    El (sigmaC A B) = ZF.sigmaEl tagPair (El A) (fun x => El (B x)) := ZF.snd_pair _ _
theorem El_pathC (A a b : V) :
    El (pathC A a b) = ZF.sep (fun x => x = a ∧ x = b) (El A) := ZF.snd_pair _ _
theorem El_ipiC (A : V) : El (ipiC A) = El A := ZF.snd_pair _ _

theorem codeTag_emptyC : codeTag emptyC = tagEmpty := by simp [codeTag, emptyC, ZF.fst_pair]
theorem codeTag_piC (A B) : codeTag (piC A B) = tagPi := by simp [codeTag, piC, ZF.fst_pair]
theorem codeTag_sigmaC (A B) : codeTag (sigmaC A B) = tagSigma := by simp [codeTag, sigmaC, ZF.fst_pair]
theorem codeTag_pathC (A a b) : codeTag (pathC A a b) = tagPath := by simp [codeTag, pathC, ZF.fst_pair]
theorem codeTag_ipiC (A) : codeTag (ipiC A) = tagIPi := by simp [codeTag, ipiC, ZF.fst_pair]

theorem mem_El_piC {A : V} {B : V → V} {v : V} :
    v ∈ El (piC A B) ↔ ∃ f : V → V, (∀ x ∈ El A, f x ∈ El (B x)) ∧ v = lamVal (El A) f := by
  rw [El_piC, ZF.mem_piEl]; rfl

theorem mem_El_sigmaC {A : V} {B : V → V} {v : V} :
    v ∈ El (sigmaC A B) ↔ ∃ x ∈ El A, ∃ y ∈ El (B x), v = pairVal x y := by
  rw [El_sigmaC, ZF.mem_sigmaEl]; rfl

theorem mem_El_pathC {A a b v : V} :
    v ∈ El (pathC A a b) ↔ v ∈ El A ∧ v = a ∧ v = b := by
  rw [El_pathC, ZF.mem_sep]

theorem piC_congr {A : V} {B B' : V → V} (h : ∀ x ∈ El A, B x = B' x) :
    piC A B = piC A B' := by
  unfold piC
  congr 1
  · congr 1; congr 1; exact ZF.graph_congr h
  · apply ZF.ext; intro v; simp only [ZF.mem_piEl]
    constructor <;> rintro ⟨f, hf, rfl⟩
    · exact ⟨f, fun x hx => by rw [← h x hx]; exact hf x hx, rfl⟩
    · exact ⟨f, fun x hx => by rw [h x hx]; exact hf x hx, rfl⟩

theorem sigmaC_congr {A : V} {B B' : V → V} (h : ∀ x ∈ El A, B x = B' x) :
    sigmaC A B = sigmaC A B' := by
  unfold sigmaC
  congr 1
  · congr 1; congr 1; exact ZF.graph_congr h
  · apply ZF.ext; intro v; simp only [ZF.mem_sigmaEl]
    constructor <;> rintro ⟨x, hx, y, hy, rfl⟩
    · exact ⟨x, hx, y, by rw [← h x hx]; exact hy, rfl⟩
    · exact ⟨x, hx, y, by rw [h x hx]; exact hy, rfl⟩

theorem piC_inj {A A' : V} {B B' : V → V} (h : piC A B = piC A' B') :
    A = A' ∧ ∀ x ∈ El A, B x = B' x := by
  have h1 := (ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h).1).2)
  exact ⟨h1.1, (ZF.graph_inj h1.2).2⟩

theorem sigmaC_inj {A A' : V} {B B' : V → V} (h : sigmaC A B = sigmaC A' B') :
    A = A' ∧ ∀ x ∈ El A, B x = B' x := by
  have h1 := (ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h).1).2)
  exact ⟨h1.1, (ZF.graph_inj h1.2).2⟩

theorem pathC_inj {A A' a a' b b' : V} (h : pathC A a b = pathC A' a' b') :
    A = A' ∧ a = a' ∧ b = b' := by
  have h1 := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h).1).2
  have h2 := ZF.pair_inj h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem ipiC_inj {A A' : V} (h : ipiC A = ipiC A') : A = A' :=
  (ZF.pair_inj (ZF.pair_inj h).1).2

/-! ## Layered well-formedness and universes -/

/-- One layer of well-formed type codes, closed under `empty`, `Π`, `Σ`, `Path`, `IPi`,
and any universe codes allowed by `U`. -/
inductive WFLayer (U : V → Prop) : V → Prop
  | empty : WFLayer U emptyC
  | univ {c} : U c → WFLayer U c
  | pi {A : V} {B : V → V} :
      WFLayer U A → (∀ x ∈ El A, WFLayer U (B x)) → WFLayer U (piC A B)
  | sigma {A : V} {B : V → V} :
      WFLayer U A → (∀ x ∈ El A, WFLayer U (B x)) → WFLayer U (sigmaC A B)
  | path {A a b : V} :
      WFLayer U A → a ∈ El A → b ∈ El A → WFLayer U (pathC A a b)
  | ipi {A : V} :
      WFLayer U A → WFLayer U (ipiC A)

theorem WFLayer.mono {U₁ U₂ : V → Prop} (h : ∀ c, U₁ c → U₂ c) {c : V}
    (hc : WFLayer U₁ c) : WFLayer U₂ c := by
  induction hc with
  | empty => exact .empty
  | univ hu => exact .univ (h _ hu)
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | sigma _ _ ihA ihB => exact .sigma ihA ihB
  | path _ ha hb ihA => exact .path ihA ha hb
  | ipi _ ihA => exact .ipi ihA

/-- Well-formed type codes of level `l`, defined by well-founded recursion on `l`. -/
def WF : Nat → V → Prop
  | 0 => WFLayer (fun _ => False)
  | l + 1 => WFLayer fun c =>
      ∃ k : Nat, ∃ (_ : k ≤ l),
        c = ZF.pair (ZF.pair tagUniv (ZF.natV k)) (ZF.sep (WF k) (Vt k))
termination_by l => l
decreasing_by omega

/-- The element set of the `l`-th universe `U_l`: all well-formed codes of level `l` in `Vt l`. -/
noncomputable def univEl (l : Nat) : V := ZF.sep (WF l) (Vt l)

/-- Code of the `l`-th universe `U_l`. -/
noncomputable def univC (l : Nat) : V :=
  ZF.pair (ZF.pair tagUniv (ZF.natV l)) (univEl l)

theorem El_univC (l : Nat) : El (univC l) = univEl l := ZF.snd_pair _ _

theorem codeTag_univC (l : Nat) : codeTag (univC l) = tagUniv := by
  simp [codeTag, univC, ZF.fst_pair]

theorem mem_El_univC {l : Nat} {c : V} : c ∈ El (univC l) ↔ c ∈ Vt l ∧ WF l c := by
  rw [El_univC, univEl, ZF.mem_sep]

/-- A predicate for universe codes below level `l`. -/
def UnivBelow : Nat → V → Prop
  | 0, _ => False
  | l + 1, c => ∃ k ≤ l, c = univC k

theorem WF_eq_WFLayer (l : Nat) : WF l = WFLayer (UnivBelow l) := by
  cases l with
  | zero => unfold WF; rfl
  | succ l =>
    funext c
    conv => lhs; unfold WF
    have hpred :
        (fun c => ∃ k : Nat, ∃ (_ : k ≤ l),
          c = ZF.pair (ZF.pair tagUniv (ZF.natV k)) (ZF.sep (WF k) (Vt k))) =
        UnivBelow (l + 1) := by
      funext x
      exact propext ⟨fun ⟨k, hk, hx⟩ => ⟨k, hk, hx⟩, fun ⟨k, hk, hx⟩ => ⟨k, hk, hx⟩⟩
    rw [hpred]

theorem WF_empty (l : Nat) : WF l emptyC := by
  rw [WF_eq_WFLayer]; exact .empty

theorem WF_univ {k l : Nat} (h : k < l) : WF l (univC k) := by
  cases l with
  | zero => omega
  | succ l =>
    rw [WF_eq_WFLayer]
    exact .univ ⟨k, Nat.lt_succ_iff.1 h, rfl⟩

theorem WF_pi {l : Nat} {A : V} {B : V → V}
    (hA : WF l A) (hB : ∀ x ∈ El A, WF l (B x)) : WF l (piC A B) := by
  rw [WF_eq_WFLayer] at *; exact .pi hA hB

theorem WF_sigma {l : Nat} {A : V} {B : V → V}
    (hA : WF l A) (hB : ∀ x ∈ El A, WF l (B x)) : WF l (sigmaC A B) := by
  rw [WF_eq_WFLayer] at *; exact .sigma hA hB

theorem WF_path {l : Nat} {A a b : V}
    (hA : WF l A) (ha : a ∈ El A) (hb : b ∈ El A) : WF l (pathC A a b) := by
  rw [WF_eq_WFLayer] at *; exact .path hA ha hb

theorem WF_ipi {l : Nat} {A : V} (hA : WF l A) : WF l (ipiC A) := by
  rw [WF_eq_WFLayer] at *; exact .ipi hA

theorem WF_mono {l : Nat} {c : V} (hc : WF l c) : WF (l + 1) c := by
  rw [WF_eq_WFLayer] at *
  refine hc.mono fun _ hu => ?_
  cases l with
  | zero => exact False.elim hu
  | succ m =>
    obtain ⟨k, hk, rfl⟩ := hu
    exact ⟨k, Nat.le_succ_of_le hk, rfl⟩

theorem WF_le {l l' : Nat} (hle : l ≤ l') {c : V} (hc : WF l c) : WF l' c := by
  induction hle with
  | refl => exact hc
  | step _ ih => exact WF_mono ih

/-! ## Smallness: every `WF l` code (`l ≤ 4`) lies in `Vt l` -/

private theorem fst_mem_level {U : V} (hU : Level U) {a b : V} (h : ZF.pair a b ∈ U) : a ∈ U :=
  hU.trans_mem (ZF.mem_singleton.2 rfl) (hU.trans_mem (ZF.mem_upair.2 (.inl rfl)) h)

private theorem snd_mem_level {U : V} (hU : Level U) {a b : V} (h : ZF.pair a b ∈ U) : b ∈ U :=
  hU.trans_mem (ZF.mem_upair.2 (.inr rfl)) (hU.trans_mem (ZF.mem_upair.2 (.inr rfl)) h)

theorem El_mem_Vt {l : Nat} {c : V} (hc : WF l c) (hm : c ∈ Vt l) : El c ∈ Vt l := by
  rw [WF_eq_WFLayer] at hc
  cases hc with
  | empty => rw [El_emptyC]; exact (Vt_level l).empty_mem
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ m =>
      obtain ⟨k, _, rfl⟩ := hu
      rw [El_univC]; exact snd_mem_level (Vt_level (m + 1)) hm
  | pi _ _ => rw [El_piC]; exact snd_mem_level (Vt_level l) hm
  | sigma _ _ => rw [El_sigmaC]; exact snd_mem_level (Vt_level l) hm
  | path _ _ _ => rw [El_pathC]; exact snd_mem_level (Vt_level l) hm
  | ipi _ => rw [El_ipiC]; exact snd_mem_level (Vt_level l) hm

theorem WF_mem_Vt {l : Nat} (hl : l ≤ 4) {c : V} (hc : WF l c) : c ∈ Vt l := by
  have hL := Vt_level l
  rw [WF_eq_WFLayer] at hc
  induction hc with
  | empty =>
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem 2) hL.empty_mem) hL.empty_mem
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ m =>
      obtain ⟨k, hk, rfl⟩ := hu
      have hk4 : k < 4 := by omega
      have hVtk : Vt k ∈ Vt (m + 1) := Vt_le (Nat.succ_le_succ hk) (Vt_mem_succ hk4)
      exact hL.pair_mem (hL.pair_mem (hL.natV_mem 7) (hL.natV_mem k)) (hL.sep_mem _ hVtk)
  | @pi A B hA hB ihA ihB =>
    have hElA : El A ∈ Vt l := El_mem_Vt (by rw [WF_eq_WFLayer]; exact hA) ihA
    have hElB : ∀ x ∈ El A, El (B x) ∈ Vt l := fun x hx =>
      El_mem_Vt (by rw [WF_eq_WFLayer]; exact hB x hx) (ihB x hx)
    exact hL.pair_mem
      (hL.pair_mem (hL.natV_mem 3) (hL.pair_mem ihA (hL.graph_mem hElA ihB)))
      (hL.piEl_mem (hL.natV_mem 0) hElA hElB)
  | @sigma A B hA hB ihA ihB =>
    have hElA : El A ∈ Vt l := El_mem_Vt (by rw [WF_eq_WFLayer]; exact hA) ihA
    have hElB : ∀ x ∈ El A, El (B x) ∈ Vt l := fun x hx =>
      El_mem_Vt (by rw [WF_eq_WFLayer]; exact hB x hx) (ihB x hx)
    exact hL.pair_mem
      (hL.pair_mem (hL.natV_mem 4) (hL.pair_mem ihA (hL.graph_mem hElA ihB)))
      (hL.sigmaEl_mem (hL.natV_mem 1) hElA hElB)
  | @path A a b hA ha hb ihA =>
    have hElA : El A ∈ Vt l := El_mem_Vt (by rw [WF_eq_WFLayer]; exact hA) ihA
    have haV : a ∈ Vt l := hL.trans_mem ha hElA
    have hbV : b ∈ Vt l := hL.trans_mem hb hElA
    exact hL.pair_mem
      (hL.pair_mem (hL.natV_mem 5) (hL.pair_mem ihA (hL.pair_mem haV hbV)))
      (hL.sep_mem _ hElA)
  | @ipi A hA ihA =>
    have hElA : El A ∈ Vt l := El_mem_Vt (by rw [WF_eq_WFLayer]; exact hA) ihA
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem 6) ihA) hElA

theorem WF_mem_univC {l : Nat} (hl : l ≤ 4) {c : V} (hc : WF l c) : c ∈ El (univC l) :=
  mem_El_univC.2 ⟨WF_mem_Vt hl hc, hc⟩

theorem emptyC_mem_univC0 : emptyC ∈ El (univC 0) :=
  WF_mem_univC (by decide) (WF_empty 0)

/-! ## Inversion, non-emptiness, and `TyCode` -/

/-- A valid semantic type code at any level up to `U_4`. -/
def TyCode (c : V) : Prop := WF 5 c

theorem TyCode_of_WF {l : Nat} (hl : l ≤ 5) {c : V} (hc : WF l c) : TyCode c :=
  WF_le hl hc

theorem TyCode_univC {l : Nat} (hl : l ≤ 4) : TyCode (univC l) :=
  WF_univ (Nat.lt_succ_of_le hl)

theorem WF_ne_empty : ∀ {l c}, WF l c → c ≠ ZF.empty := by
  intro l c hc
  rw [WF_eq_WFLayer] at hc
  cases hc with
  | empty => exact ZF.pair_ne_empty _ _
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ => obtain ⟨_, _, rfl⟩ := hu; exact ZF.pair_ne_empty _ _
  | pi _ _ => exact ZF.pair_ne_empty _ _
  | sigma _ _ => exact ZF.pair_ne_empty _ _
  | path _ _ _ => exact ZF.pair_ne_empty _ _
  | ipi _ => exact ZF.pair_ne_empty _ _

theorem TyCode_ne_empty {c : V} (hc : TyCode c) : c ≠ ZF.empty := WF_ne_empty hc

/-- No element of a well-formed type is `ZF.empty`. -/
theorem WF_mem_ne_empty : ∀ {l c x}, WF l c → x ∈ El c → x ≠ ZF.empty := by
  intro l
  induction l with
  | zero =>
    intro c x hc hx
    rw [WF_eq_WFLayer] at hc
    induction hc with
    | empty => rw [El_emptyC] at hx; exact absurd hx (ZF.not_mem_empty x)
    | univ hu => exact False.elim hu
    | pi _ _ _ _ =>
      obtain ⟨_, _, rfl⟩ := mem_El_piC.1 hx
      exact ZF.pair_ne_empty _ _
    | sigma _ _ _ _ =>
      obtain ⟨_, _, _, _, rfl⟩ := mem_El_sigmaC.1 hx
      exact ZF.pair_ne_empty _ _
    | path _ _ _ ihA => exact ihA (mem_El_pathC.1 hx).1
    | ipi _ ihA => rw [El_ipiC] at hx; exact ihA hx
  | succ m _ =>
    intro c x hc hx
    rw [WF_eq_WFLayer] at hc
    induction hc with
    | empty => rw [El_emptyC] at hx; exact absurd hx (ZF.not_mem_empty x)
    | univ hu =>
      obtain ⟨k, _, rfl⟩ := hu
      exact WF_ne_empty (mem_El_univC.1 hx).2
    | pi _ _ _ _ =>
      obtain ⟨_, _, rfl⟩ := mem_El_piC.1 hx
      exact ZF.pair_ne_empty _ _
    | sigma _ _ _ _ =>
      obtain ⟨_, _, _, _, rfl⟩ := mem_El_sigmaC.1 hx
      exact ZF.pair_ne_empty _ _
    | path _ _ _ ihA => exact ihA (mem_El_pathC.1 hx).1
    | ipi _ ihA => rw [El_ipiC] at hx; exact ihA hx

theorem TyCode_mem_ne_empty {c x : V} (hc : TyCode c) (hx : x ∈ El c) : x ≠ ZF.empty :=
  WF_mem_ne_empty hc hx

private theorem tag_clash {x y : V} {m n : Nat} (hxy : x = y)
    (hx : codeTag x = ZF.natV m) (hy : codeTag y = ZF.natV n) (hne : m ≠ n) : False :=
  hne (ZF.natV_inj (hx.symm.trans ((congrArg codeTag hxy).trans hy)))

theorem WF_pi_inv {l : Nat} {A : V} {B : V → V} (h : WF l (piC A B)) :
    WF l A ∧ ∀ x ∈ El A, WF l (B x) := by
  generalize hc : piC A B = c at h
  rw [WF_eq_WFLayer] at h
  cases h with
  | empty => exact False.elim (tag_clash hc (codeTag_piC _ _) codeTag_emptyC (by decide))
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨k, _, rfl⟩ := hu
      exact False.elim (tag_clash hc (codeTag_piC _ _) (codeTag_univC k) (by decide))
  | pi hA' hB' =>
    obtain ⟨rfl, hBB⟩ := piC_inj hc.symm
    exact ⟨by rw [WF_eq_WFLayer]; exact hA', fun x hx => by
      rw [← hBB x hx, WF_eq_WFLayer]; exact hB' x hx⟩
  | sigma _ _ => exact False.elim (tag_clash hc (codeTag_piC _ _) (codeTag_sigmaC _ _) (by decide))
  | path _ _ _ => exact False.elim (tag_clash hc (codeTag_piC _ _) (codeTag_pathC _ _ _) (by decide))
  | ipi _ => exact False.elim (tag_clash hc (codeTag_piC _ _) (codeTag_ipiC _) (by decide))

theorem WF_sigma_inv {l : Nat} {A : V} {B : V → V} (h : WF l (sigmaC A B)) :
    WF l A ∧ ∀ x ∈ El A, WF l (B x) := by
  generalize hc : sigmaC A B = c at h
  rw [WF_eq_WFLayer] at h
  cases h with
  | empty => exact False.elim (tag_clash hc (codeTag_sigmaC _ _) codeTag_emptyC (by decide))
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨k, _, rfl⟩ := hu
      exact False.elim (tag_clash hc (codeTag_sigmaC _ _) (codeTag_univC k) (by decide))
  | pi _ _ => exact False.elim (tag_clash hc (codeTag_sigmaC _ _) (codeTag_piC _ _) (by decide))
  | sigma hA' hB' =>
    obtain ⟨rfl, hBB⟩ := sigmaC_inj hc.symm
    exact ⟨by rw [WF_eq_WFLayer]; exact hA', fun x hx => by
      rw [← hBB x hx, WF_eq_WFLayer]; exact hB' x hx⟩
  | path _ _ _ => exact False.elim (tag_clash hc (codeTag_sigmaC _ _) (codeTag_pathC _ _ _) (by decide))
  | ipi _ => exact False.elim (tag_clash hc (codeTag_sigmaC _ _) (codeTag_ipiC _) (by decide))

theorem WF_path_inv {l : Nat} {A a b : V} (h : WF l (pathC A a b)) :
    WF l A ∧ a ∈ El A ∧ b ∈ El A := by
  generalize hc : pathC A a b = c at h
  rw [WF_eq_WFLayer] at h
  cases h with
  | empty => exact False.elim (tag_clash hc (codeTag_pathC _ _ _) codeTag_emptyC (by decide))
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨k, _, rfl⟩ := hu
      exact False.elim (tag_clash hc (codeTag_pathC _ _ _) (codeTag_univC k) (by decide))
  | pi _ _ => exact False.elim (tag_clash hc (codeTag_pathC _ _ _) (codeTag_piC _ _) (by decide))
  | sigma _ _ => exact False.elim (tag_clash hc (codeTag_pathC _ _ _) (codeTag_sigmaC _ _) (by decide))
  | path hA' ha' hb' =>
    obtain ⟨rfl, rfl, rfl⟩ := pathC_inj hc.symm
    exact ⟨by rw [WF_eq_WFLayer]; exact hA', ha', hb'⟩
  | ipi _ => exact False.elim (tag_clash hc (codeTag_pathC _ _ _) (codeTag_ipiC _) (by decide))

theorem WF_ipi_inv {l : Nat} {A : V} (h : WF l (ipiC A)) : WF l A := by
  generalize hc : ipiC A = c at h
  rw [WF_eq_WFLayer] at h
  cases h with
  | empty => exact False.elim (tag_clash hc (codeTag_ipiC _) codeTag_emptyC (by decide))
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨k, _, rfl⟩ := hu
      exact False.elim (tag_clash hc (codeTag_ipiC _) (codeTag_univC k) (by decide))
  | pi _ _ => exact False.elim (tag_clash hc (codeTag_ipiC _) (codeTag_piC _ _) (by decide))
  | sigma _ _ => exact False.elim (tag_clash hc (codeTag_ipiC _) (codeTag_sigmaC _ _) (by decide))
  | path _ _ _ => exact False.elim (tag_clash hc (codeTag_ipiC _) (codeTag_pathC _ _ _) (by decide))
  | ipi hA' =>
    rw [← ipiC_inj hc.symm, WF_eq_WFLayer]
    exact hA'

end LyrenSoundness.SetModel
