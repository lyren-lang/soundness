import LyrenSoundness.SetModel.Sets

/-!
# F1 values, intensional type codes, and inductive carriers

Values and type codes for the complete F1 set model, built over `LyrenSoundness.SetModel.V`:
- `Π`, `Σ`, `PathP`, `(i : I) → A`, `U_0 .. U_4`
- `nat` (`natVal n`), `le m n` (subsingleton: `{unitVal}` if `m ≤ n`, `∅` if `m > n`)
- `bool` (`boolVal true` / `boolVal false`), `u32` (`u32Val n`)
- `idTy A a b` (`{reflVal a}` if `a = b`, `∅` if `a ≠ b`)
- `data d ps spec` (finitary initial algebra `⋃_{n : Nat} dataStage spec n` in `Vt l`,
  with stage-independent `dataElimVal`)
-/

namespace LyrenSoundness.F1

open LyrenSoundness.SetModel

attribute [local instance] Classical.propDecidable

/-! ## Tags -/

noncomputable def tagLam : V := ZF.natV 0
noncomputable def tagPair : V := ZF.natV 1
noncomputable def tagNat : V := ZF.natV 2
noncomputable def tagUnit : V := ZF.natV 3
noncomputable def tagBool : V := ZF.natV 4
noncomputable def tagU32 : V := ZF.natV 5
noncomputable def tagRefl : V := ZF.natV 6
noncomputable def tagCtor : V := ZF.natV 7

noncomputable def tagEmpty : V := ZF.natV 10
noncomputable def tagPi : V := ZF.natV 11
noncomputable def tagSigma : V := ZF.natV 12
noncomputable def tagPath : V := ZF.natV 13
noncomputable def tagIPi : V := ZF.natV 14
noncomputable def tagUniv : V := ZF.natV 15
noncomputable def tagNatTy : V := ZF.natV 16
noncomputable def tagLeTy : V := ZF.natV 17
noncomputable def tagBoolTy : V := ZF.natV 18
noncomputable def tagU32Ty : V := ZF.natV 19
noncomputable def tagIdTy : V := ZF.natV 20
noncomputable def tagDataTy : V := ZF.natV 21

/-! ## Encoded lists and countable unions -/

/-- Encode a `List V` as a right-nested Kuratowski tuple ending in `ZF.empty`. -/
noncomputable def listV : List V → V
  | [] => ZF.empty
  | x :: xs => ZF.pair x (listV xs)

theorem listV_inj : ∀ {xs ys : List V}, listV xs = listV ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm (ZF.pair_ne_empty _ _)
  | _ :: _, [], h => absurd h (ZF.pair_ne_empty _ _)
  | _ :: _, _ :: _, h => by
    obtain ⟨h1, h2⟩ := ZF.pair_inj h
    rw [h1, listV_inj h2]

theorem listV_mem_Vt {l : Nat} : ∀ {xs : List V}, (∀ x ∈ xs, x ∈ Vt l) → listV xs ∈ Vt l
  | [], _ => (Vt_level l).empty_mem
  | x :: _, h =>
    (Vt_level l).pair_mem (h x (List.mem_cons_self ..))
      (listV_mem_Vt fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Decode a `ZF.natV n` back to `n` (returns `0` on non-numerals). -/
noncomputable def natVDecode (v : V) : Nat :=
  if h : ∃ n : Nat, v = ZF.natV n then Classical.choose h else 0

theorem natVDecode_natV (n : Nat) : natVDecode (ZF.natV n) = n := by
  have h : ∃ k : Nat, ZF.natV n = ZF.natV k := ⟨n, rfl⟩
  unfold natVDecode
  rw [dif_pos h]
  exact (ZF.natV_inj (Classical.choose_spec h)).symm

/-- Countable union `⋃_{n : Nat} F n` in `V`. -/
noncomputable def iUnionNat (F : Nat → V) : V :=
  ZF.sUnion (ZF.replace ZF.natSet (fun k => F (natVDecode k)))

theorem mem_iUnionNat {F : Nat → V} {z : V} : z ∈ iUnionNat F ↔ ∃ n : Nat, z ∈ F n := by
  rw [iUnionNat, ZF.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨k, hk, rfl⟩ := ZF.mem_replace.1 hy
    obtain ⟨n, rfl⟩ := ZF.mem_natSet.1 hk
    rw [natVDecode_natV] at hzy
    exact ⟨n, hzy⟩
  · rintro ⟨n, hzn⟩
    refine ⟨F n, ZF.mem_replace.2 ⟨ZF.natV n, ZF.mem_natSet.2 ⟨n, rfl⟩, ?_⟩, hzn⟩
    rw [natVDecode_natV]

theorem iUnionNat_mem_Vt {l : Nat} {F : Nat → V} (hF : ∀ n, F n ∈ Vt l) :
    iUnionNat F ∈ Vt l :=
  (Vt_level l).sUnion_mem ((Vt_level l).replace_mem (Vt_level l).natSet_mem fun _ _ => hF _)

theorem snd_mem_Vt {l : Nat} {x : V} (hx : x ∈ Vt l) : ZF.snd x ∈ Vt l := by
  unfold ZF.snd
  split
  · next h =>
    have hL := Vt_level l
    obtain ⟨a, ha⟩ := Classical.choose_spec h
    generalize Classical.choose h = b at ha ⊢
    have h1 : ZF.upair a b ∈ x := by
      rw [ha, ZF.pair]; exact ZF.mem_upair.2 (.inr rfl)
    have h2 : b ∈ ZF.upair a b := ZF.mem_upair.2 (.inr rfl)
    exact hL.trans_mem h2 (hL.trans_mem h1 hx)
  · exact (Vt_level l).empty_mem

/-! ## Value constructors and eliminators -/

noncomputable def lamVal (D : V) (f : V → V) : V := ZF.lamV tagLam D f

noncomputable def appVal (g x : V) : V :=
  if h : ∃ gr, g = ZF.pair tagLam gr then ZF.lookup (Classical.choose h) x else ZF.empty

theorem appVal_lamVal {D : V} {f : V → V} {x : V} (hx : x ∈ D) :
    appVal (lamVal D f) x = f x := by
  have h : ∃ gr, lamVal D f = ZF.pair tagLam gr := ⟨ZF.graph D f, rfl⟩
  unfold appVal
  rw [dif_pos h]
  have hgr : Classical.choose h = ZF.graph D f := (ZF.pair_inj (Classical.choose_spec h)).2.symm
  rw [hgr, ZF.lookup_graph hx]

theorem lamVal_congr {D : V} {f g : V → V} (h : ∀ x ∈ D, f x = g x) :
    lamVal D f = lamVal D g :=
  congrArg (ZF.pair tagLam) (ZF.graph_congr h)

noncomputable def appMany (f : V) (args : List V) : V :=
  args.foldl appVal f

theorem appMany_nil (f : V) : appMany f [] = f := rfl

theorem appMany_cons (f a : V) (args : List V) :
    appMany f (a :: args) = appMany (appVal f a) args := rfl

theorem appMany_append (f : V) (xs ys : List V) :
    appMany f (xs ++ ys) = appMany (appMany f xs) ys := by
  simp [appMany, List.foldl_append]

noncomputable def pairVal (a b : V) : V := ZF.pairV tagPair a b
noncomputable def fstVal (p : V) : V := ZF.fst (ZF.snd p)
noncomputable def sndVal (p : V) : V := ZF.snd (ZF.snd p)

theorem fstVal_pairVal (a b : V) : fstVal (pairVal a b) = a := by
  simp [fstVal, pairVal, ZF.pairV, ZF.snd_pair, ZF.fst_pair]

theorem sndVal_pairVal (a b : V) : sndVal (pairVal a b) = b := by
  simp [sndVal, pairVal, ZF.pairV, ZF.snd_pair]

/-- Tagged natural number value `n`. -/
noncomputable def natVal (n : Nat) : V := ZF.pair tagNat (ZF.natV n)

theorem natVal_inj {m n : Nat} (h : natVal m = natVal n) : m = n :=
  ZF.natV_inj (ZF.pair_inj h).2

/-- Decode a `natVal n` back to `n` (default `0`). -/
noncomputable def natDecode (v : V) : Nat :=
  if h : ∃ n : Nat, v = natVal n then Classical.choose h else 0

theorem natDecode_natVal (n : Nat) : natDecode (natVal n) = n := by
  have h : ∃ k : Nat, natVal n = natVal k := ⟨n, rfl⟩
  unfold natDecode
  rw [dif_pos h]
  exact (natVal_inj (Classical.choose_spec h)).symm

/-- Recursive value for `natElim P z s n`. -/
noncomputable def natElimVal (z s : V) : Nat → V
  | 0 => z
  | n + 1 => appVal (appVal s (natVal n)) (natElimVal z s n)

/-- Unique proof witness for any true order `m ≤ n`. -/
noncomputable def unitVal : V := ZF.pair tagUnit ZF.empty

/-- Tagged boolean value. -/
noncomputable def boolVal (b : Bool) : V := ZF.pair tagBool (ZF.natV (if b then 1 else 0))

theorem boolVal_inj {a b : Bool} (h : boolVal a = boolVal b) : a = b := by
  have h1 := ZF.natV_inj (ZF.pair_inj h).2
  cases a <;> cases b <;> simp_all

/-- Tagged `u32` value. -/
noncomputable def u32Val (n : UInt32) : V := ZF.pair tagU32 (ZF.natV n.toNat)

/-- Tagged `refl a` witness for `Id A a a`. -/
noncomputable def reflVal (a : V) : V := ZF.pair tagRefl a

/-- Tagged constructor value for ordinary inductive types: `(c, (nr, rs))`. -/
noncomputable def ctorVal (c : Nat) (nr rs : List V) : V :=
  ZF.pair tagCtor (ZF.pair (ZF.natV c) (ZF.pair (listV nr) (listV rs)))

theorem ctorVal_inj {c c' : Nat} {nr nr' rs rs' : List V}
    (h : ctorVal c nr rs = ctorVal c' nr' rs') :
    c = c' ∧ nr = nr' ∧ rs = rs' := by
  have h1 := ZF.pair_inj (ZF.pair_inj h).2
  have h2 := ZF.pair_inj h1.2
  exact ⟨ZF.natV_inj h1.1, listV_inj h2.1, listV_inj h2.2⟩

theorem ctorVal_ne_empty (c : Nat) (nr rs : List V) : ctorVal c nr rs ≠ ZF.empty :=
  ZF.pair_ne_empty _ _

/-! ## Finitary inductive carriers and eliminator -/

/-- Set of encoded `m`-element lists `listV rs` with every element in `S`. -/
noncomputable def listProd (S : V) : Nat → V
  | 0 => ZF.singleton ZF.empty
  | m + 1 =>
      ZF.sUnion (ZF.replace S (fun r => ZF.replace (listProd S m) (fun rs => ZF.pair r rs)))

theorem mem_listProd {S : V} : ∀ {m : Nat} {z : V},
    z ∈ listProd S m ↔ ∃ rs : List V, rs.length = m ∧ (∀ r ∈ rs, r ∈ S) ∧ z = listV rs
  | 0, z => by
    simp only [listProd, ZF.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, fun _ h => by simp at h, rfl⟩
    · rintro ⟨rs, hlen, _, rfl⟩
      cases rs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | m + 1, z => by
    simp only [listProd, ZF.mem_sUnion, ZF.mem_replace]
    constructor
    · rintro ⟨y, ⟨r, hr, rfl⟩, hz⟩
      obtain ⟨rsv, hrsv, rfl⟩ := ZF.mem_replace.1 hz
      obtain ⟨rs, hlen, hrs, rfl⟩ := mem_listProd.1 hrsv
      refine ⟨r :: rs, by simp [hlen], ?_, rfl⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hr
      · exact hrs x hx
    · rintro ⟨rs, hlen, hrs, rfl⟩
      cases rs with
      | nil => simp at hlen
      | cons r rs =>
        refine ⟨ZF.replace (listProd S m) (fun rsv => ZF.pair r rsv),
          ⟨r, hrs r (List.mem_cons_self ..), rfl⟩, ?_⟩
        refine ZF.mem_replace.2 ⟨listV rs, mem_listProd.2 ⟨rs, by simpa using hlen,
          fun x hx => hrs x (List.mem_cons_of_mem _ hx), rfl⟩, rfl⟩

theorem listProd_mem_Vt {l : Nat} {S : V} (hS : S ∈ Vt l) : ∀ m, listProd S m ∈ Vt l
  | 0 => (Vt_level l).singleton_mem (Vt_level l).empty_mem
  | m + 1 =>
    (Vt_level l).sUnion_mem ((Vt_level l).replace_mem hS fun _ hr =>
      (Vt_level l).replace_mem (listProd_mem_Vt hS m) fun _ hrsv =>
        (Vt_level l).pair_mem ((Vt_level l).trans_mem hr hS)
          ((Vt_level l).trans_mem hrsv (listProd_mem_Vt hS m)))

theorem listProd_mono {S₁ S₂ : V} (h : ∀ x ∈ S₁, x ∈ S₂) {m : Nat} {z : V}
    (hz : z ∈ listProd S₁ m) : z ∈ listProd S₂ m := by
  obtain ⟨rs, hlen, hrs, rfl⟩ := mem_listProd.1 hz
  exact mem_listProd.2 ⟨rs, hlen, fun r hr => h r (hrs r hr), rfl⟩

/-- One constructor's image at stage `S`: `{ ctorVal c nr rs | listV nr ∈ NR, rs ∈ S^m }`. -/
noncomputable def ctorStep (c : Nat) (NR : V) (m : Nat) (S : V) : V :=
  ZF.sUnion (ZF.replace NR (fun nrv =>
    ZF.replace (listProd S m) (fun rsv => ZF.pair tagCtor (ZF.pair (ZF.natV c) (ZF.pair nrv rsv)))))

theorem mem_ctorStep {c : Nat} {NR : V} {m : Nat} {S z : V} :
    z ∈ ctorStep c NR m S ↔
      ∃ nrv ∈ NR, ∃ rs : List V, rs.length = m ∧ (∀ r ∈ rs, r ∈ S) ∧
        z = ZF.pair tagCtor (ZF.pair (ZF.natV c) (ZF.pair nrv (listV rs))) := by
  simp only [ctorStep, ZF.mem_sUnion, ZF.mem_replace]
  constructor
  · rintro ⟨y, ⟨nrv, hnrv, rfl⟩, hz⟩
    obtain ⟨rsv, hrsv, rfl⟩ := ZF.mem_replace.1 hz
    obtain ⟨rs, hlen, hrs, rfl⟩ := mem_listProd.1 hrsv
    exact ⟨nrv, hnrv, rs, hlen, hrs, rfl⟩
  · rintro ⟨nrv, hnrv, rs, hlen, hrs, rfl⟩
    refine ⟨_, ⟨nrv, hnrv, rfl⟩, ?_⟩
    exact ZF.mem_replace.2 ⟨listV rs, mem_listProd.2 ⟨rs, hlen, hrs, rfl⟩, rfl⟩

theorem ctorStep_mem_Vt {l : Nat} {c : Nat} {NR : V} {m : Nat} {S : V}
    (hNR : NR ∈ Vt l) (hS : S ∈ Vt l) : ctorStep c NR m S ∈ Vt l :=
  (Vt_level l).sUnion_mem ((Vt_level l).replace_mem hNR fun _ hnrv =>
    (Vt_level l).replace_mem (listProd_mem_Vt hS m) fun _ hrsv =>
      (Vt_level l).pair_mem ((Vt_level l).natV_mem _)
        ((Vt_level l).pair_mem ((Vt_level l).natV_mem _)
          ((Vt_level l).pair_mem ((Vt_level l).trans_mem hnrv hNR)
            ((Vt_level l).trans_mem hrsv (listProd_mem_Vt hS m)))))

theorem ctorStep_mono {c : Nat} {NR : V} {m : Nat} {S₁ S₂ : V} (h : ∀ x ∈ S₁, x ∈ S₂)
    {z : V} (hz : z ∈ ctorStep c NR m S₁) : z ∈ ctorStep c NR m S₂ := by
  obtain ⟨nrv, hnrv, rs, hlen, hrs, rfl⟩ := mem_ctorStep.1 hz
  exact mem_ctorStep.2 ⟨nrv, hnrv, rs, hlen, fun r hr => h r (hrs r hr), rfl⟩

/-- Union of all constructors in `spec` starting at constructor index `c`. -/
noncomputable def unionCtors : List (V × Nat) → Nat → V → V
  | [], _, _ => ZF.empty
  | (NR, m) :: rest, c, S => ZF.union (ctorStep c NR m S) (unionCtors rest (c + 1) S)

theorem mem_unionCtors : ∀ {spec : List (V × Nat)} {base : Nat} {S z : V},
    z ∈ unionCtors spec base S ↔
      ∃ i NR m, spec[i]? = some (NR, m) ∧ z ∈ ctorStep (base + i) NR m S
  | [], _, _, z => by
    simp only [unionCtors, List.getElem?_nil]
    exact ⟨fun h => absurd h (ZF.not_mem_empty z), fun ⟨_, _, _, h, _⟩ => by cases h⟩
  | (NR, m) :: rest, base, S, z => by
    simp only [unionCtors, ZF.mem_union, mem_unionCtors]
    constructor
    · rintro (h | ⟨i, NR', m', hi, hz⟩)
      · exact ⟨0, NR, m, rfl, by simpa using h⟩
      · exact ⟨i + 1, NR', m', hi, by rwa [show base + (i + 1) = base + 1 + i by omega]⟩
    · rintro ⟨i, NR', m', hi, hz⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact .inl (by simpa using hz)
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi
        exact .inr ⟨i, NR', m', hi, by rwa [show base + 1 + i = base + (i + 1) by omega]⟩

theorem unionCtors_mem_Vt {l : Nat} : ∀ {spec : List (V × Nat)} {base : Nat} {S : V},
    (∀ p ∈ spec, p.1 ∈ Vt l) → S ∈ Vt l → unionCtors spec base S ∈ Vt l
  | [], _, _, _, _ => (Vt_level l).empty_mem
  | (NR, m) :: _, _, _, hspec, hS =>
    (Vt_level l).union_mem
      (ctorStep_mem_Vt (hspec (NR, m) (List.mem_cons_self ..)) hS)
      (unionCtors_mem_Vt (fun p hp => hspec p (List.mem_cons_of_mem _ hp)) hS)

theorem unionCtors_mono {spec : List (V × Nat)} {base : Nat} {S₁ S₂ : V}
    (h : ∀ x ∈ S₁, x ∈ S₂) {z : V} (hz : z ∈ unionCtors spec base S₁) :
    z ∈ unionCtors spec base S₂ := by
  obtain ⟨i, NR, m, hi, hzc⟩ := mem_unionCtors.1 hz
  exact mem_unionCtors.2 ⟨i, NR, m, hi, ctorStep_mono h hzc⟩

/-- The `n`-th iterative stage of an inductive type specified by `spec`. -/
noncomputable def dataStage (spec : List (V × Nat)) : Nat → V
  | 0 => ZF.empty
  | n + 1 => unionCtors spec 0 (dataStage spec n)

theorem dataStage_mem_Vt {l : Nat} {spec : List (V × Nat)} (hspec : ∀ p ∈ spec, p.1 ∈ Vt l) :
    ∀ n, dataStage spec n ∈ Vt l
  | 0 => (Vt_level l).empty_mem
  | n + 1 => unionCtors_mem_Vt hspec (dataStage_mem_Vt hspec n)

theorem dataStage_mono {spec : List (V × Nat)} : ∀ {m n : Nat}, m ≤ n →
    ∀ z ∈ dataStage spec m, z ∈ dataStage spec n
  | 0, _, _, z, hz => absurd hz (ZF.not_mem_empty z)
  | m + 1, 0, h, _, _ => by omega
  | m + 1, n + 1, h, z, hz =>
    unionCtors_mono (fun x hx => dataStage_mono (Nat.le_of_succ_le_succ h) x hx) hz

/-- The carrier set of an inductive type `spec`: `⋃_{n : Nat} dataStage spec n`. -/
noncomputable def dataEl (spec : List (V × Nat)) : V := iUnionNat (dataStage spec)

theorem mem_dataEl {spec : List (V × Nat)} {z : V} :
    z ∈ dataEl spec ↔ ∃ n, z ∈ dataStage spec n :=
  mem_iUnionNat

theorem dataEl_mem_Vt {l : Nat} {spec : List (V × Nat)} (hspec : ∀ p ∈ spec, p.1 ∈ Vt l) :
    dataEl spec ∈ Vt l :=
  iUnionNat_mem_Vt (dataStage_mem_Vt hspec)

theorem empty_not_mem_dataEl (spec : List (V × Nat)) : ZF.empty ∉ dataEl spec := by
  intro h
  obtain ⟨n, hn⟩ := mem_dataEl.1 h
  cases n with
  | zero => exact ZF.not_mem_empty _ hn
  | succ n =>
    obtain ⟨_, _, _, _, hvc⟩ := mem_unionCtors.1 hn
    obtain ⟨_, _, _, _, _, heq⟩ := mem_ctorStep.1 hvc
    exact ZF.pair_ne_empty _ _ heq.symm

theorem exists_stage_list {spec : List (V × Nat)} : ∀ {rs : List V},
    (∀ r ∈ rs, r ∈ dataEl spec) → ∃ N, ∀ r ∈ rs, r ∈ dataStage spec N
  | [], _ => ⟨0, fun _ h => by simp at h⟩
  | r :: rs, hrs => by
    obtain ⟨N₁, hN₁⟩ := mem_dataEl.1 (hrs r (List.mem_cons_self ..))
    obtain ⟨N₂, hN₂⟩ := exists_stage_list (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
    refine ⟨max N₁ N₂, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact dataStage_mono (Nat.le_max_left N₁ N₂) _ hN₁
    · exact dataStage_mono (Nat.le_max_right N₁ N₂) _ (hN₂ x hx)

theorem mem_dataEl_of_ctor {spec : List (V × Nat)} {c : Nat} {NR : V} {m : Nat}
    {nr rs : List V} (hc : spec[c]? = some (NR, m)) (hnr : listV nr ∈ NR)
    (hlen : rs.length = m) (hrs : ∀ r ∈ rs, r ∈ dataEl spec) :
    ctorVal c nr rs ∈ dataEl spec := by
  obtain ⟨N, hN⟩ := exists_stage_list hrs
  refine mem_dataEl.2 ⟨N + 1, mem_unionCtors.2 ⟨c, NR, m, hc, ?_⟩⟩
  simpa only [Nat.zero_add] using mem_ctorStep.2 ⟨listV nr, hnr, rs, hlen, hN, rfl⟩

/-- Stage-bounded inductive eliminator on constructor values. -/
noncomputable def dataElimAt (ms : List V) : Nat → V → V
  | 0, _ => ZF.empty
  | n + 1, v =>
      if h : ∃ p : Nat × List V × List V, v = ctorVal p.1 p.2.1 p.2.2 then
        let p := Classical.choose h
        appMany (ms.getD p.1 ZF.empty) (p.2.1 ++ p.2.2 ++ p.2.2.map (dataElimAt ms n))
      else ZF.empty

theorem dataElimAt_ctorVal (ms : List V) (n c : Nat) (nr rs : List V) :
    dataElimAt ms (n + 1) (ctorVal c nr rs) =
      appMany (ms.getD c ZF.empty) (nr ++ rs ++ rs.map (dataElimAt ms n)) := by
  have h : ∃ p : Nat × List V × List V, ctorVal c nr rs = ctorVal p.1 p.2.1 p.2.2 :=
    ⟨(c, nr, rs), rfl⟩
  unfold dataElimAt
  rw [dif_pos h]
  obtain ⟨hc, hnr, hrs⟩ := ctorVal_inj (Classical.choose_spec h)
  dsimp only
  rw [← hc, ← hnr, ← hrs]

/-- A constructor spec is well-formed if every `NR` contains only encoded lists `listV nr`. -/
def SpecLists (spec : List (V × Nat)) : Prop :=
  ∀ p ∈ spec, ∀ z ∈ p.1, ∃ nr : List V, z = listV nr

theorem dataElimAt_stable {spec : List (V × Nat)} (hsl : SpecLists spec) (ms : List V) :
    ∀ {m n : Nat}, m ≤ n → ∀ v ∈ dataStage spec m, dataElimAt ms m v = dataElimAt ms n v
  | 0, _, _, v, hv => absurd hv (ZF.not_mem_empty v)
  | m + 1, 0, h, _, _ => by omega
  | m + 1, n + 1, h, v, hv => by
    obtain ⟨c, NR, k, hc, hvc⟩ := mem_unionCtors.1 hv
    obtain ⟨nrv, hnrv, rs, _, hrs, rfl⟩ := mem_ctorStep.1 hvc
    have hmem : (NR, k) ∈ spec := List.mem_of_getElem? hc
    obtain ⟨nr, rfl⟩ := hsl _ hmem nrv hnrv
    change dataElimAt ms (m + 1) (ctorVal (0 + c) nr rs) =
      dataElimAt ms (n + 1) (ctorVal (0 + c) nr rs)
    rw [dataElimAt_ctorVal, dataElimAt_ctorVal]
    congr 1; congr 1
    apply List.map_congr_left
    intro r hr
    exact dataElimAt_stable hsl ms (Nat.le_of_succ_le_succ h) r (hrs r hr)

/-- Stage-independent eliminator on `dataEl spec`. -/
noncomputable def dataElimVal (spec : List (V × Nat)) (ms : List V) (v : V) : V :=
  if h : ∃ n, v ∈ dataStage spec n then dataElimAt ms (Classical.choose h) v else ZF.empty

theorem dataElimVal_eq_at {spec : List (V × Nat)} (hsl : SpecLists spec) (ms : List V)
    {n : Nat} {v : V} (hv : v ∈ dataStage spec n) :
    dataElimVal spec ms v = dataElimAt ms n v := by
  have hex : ∃ k, v ∈ dataStage spec k := ⟨n, hv⟩
  unfold dataElimVal
  rw [dif_pos hex]
  have hk := Classical.choose_spec hex
  cases Nat.le_total (Classical.choose hex) n with
  | inl hle => exact dataElimAt_stable hsl ms hle v hk
  | inr hle => exact (dataElimAt_stable hsl ms hle v hv).symm

theorem dataElimVal_ctorVal {spec : List (V × Nat)} (hsl : SpecLists spec) (ms : List V)
    {c : Nat} {NR : V} {m : Nat} {nr rs : List V}
    (hc : spec[c]? = some (NR, m)) (hnr : listV nr ∈ NR)
    (hlen : rs.length = m) (hrs : ∀ r ∈ rs, r ∈ dataEl spec) :
    dataElimVal spec ms (ctorVal c nr rs) =
      appMany (ms.getD c ZF.empty) (nr ++ rs ++ rs.map (dataElimVal spec ms)) := by
  obtain ⟨N, hN⟩ := exists_stage_list hrs
  have hv : ctorVal c nr rs ∈ dataStage spec (N + 1) := by
    refine mem_unionCtors.2 ⟨c, NR, m, hc, ?_⟩
    simpa only [Nat.zero_add] using mem_ctorStep.2 ⟨listV nr, hnr, rs, hlen, hN, rfl⟩
  rw [dataElimVal_eq_at hsl ms hv, dataElimAt_ctorVal]
  congr 1; congr 1
  apply List.map_congr_left
  intro r hr
  exact (dataElimVal_eq_at hsl ms (hN r hr)).symm

/-! ## Type codes -/

noncomputable def El (c : V) : V := ZF.snd c
noncomputable def codeTag (c : V) : V := ZF.fst (ZF.fst c)

noncomputable def emptyC : V := ZF.pair (ZF.pair tagEmpty ZF.empty) ZF.empty

noncomputable def piC (A : V) (B : V → V) : V :=
  ZF.pair (ZF.pair tagPi (ZF.pair A (ZF.graph (El A) B)))
    (ZF.piEl tagLam (El A) (fun x => El (B x)))

noncomputable def sigmaC (A : V) (B : V → V) : V :=
  ZF.pair (ZF.pair tagSigma (ZF.pair A (ZF.graph (El A) B)))
    (ZF.sigmaEl tagPair (El A) (fun x => El (B x)))

noncomputable def pathC (A a b : V) : V :=
  ZF.pair (ZF.pair tagPath (ZF.pair A (ZF.pair a b)))
    (ZF.sep (fun x => x = a ∧ x = b) (El A))

noncomputable def ipiC (A : V) : V :=
  ZF.pair (ZF.pair tagIPi A) (El A)

noncomputable def natC : V :=
  ZF.pair (ZF.pair tagNatTy ZF.empty) (ZF.replace ZF.natSet (fun k => ZF.pair tagNat k))

noncomputable def leC (m n : Nat) : V :=
  ZF.pair (ZF.pair tagLeTy (ZF.pair (ZF.natV m) (ZF.natV n)))
    (ZF.sep (fun _ => m ≤ n) (ZF.singleton unitVal))

noncomputable def boolC : V :=
  ZF.pair (ZF.pair tagBoolTy ZF.empty) (ZF.upair (boolVal true) (boolVal false))

noncomputable def u32C : V :=
  ZF.pair (ZF.pair tagU32Ty ZF.empty)
    (ZF.sep (fun z => ∃ n : UInt32, z = u32Val n) (ZF.replace ZF.natSet (fun k => ZF.pair tagU32 k)))

noncomputable def idC (A a b : V) : V :=
  ZF.pair (ZF.pair tagIdTy (ZF.pair A (ZF.pair a b)))
    (ZF.sep (fun _ => a = b) (ZF.singleton (reflVal a)))

noncomputable def dataC (d : Nat) (ps : List V) (elSet : V) : V :=
  ZF.pair (ZF.pair tagDataTy (ZF.pair (ZF.natV d) (listV ps))) elSet

theorem El_emptyC : El emptyC = ZF.empty := ZF.snd_pair _ _
theorem El_piC (A : V) (B : V → V) : El (piC A B) = ZF.piEl tagLam (El A) (fun x => El (B x)) := ZF.snd_pair _ _
theorem El_sigmaC (A : V) (B : V → V) : El (sigmaC A B) = ZF.sigmaEl tagPair (El A) (fun x => El (B x)) := ZF.snd_pair _ _
theorem El_pathC (A a b : V) : El (pathC A a b) = ZF.sep (fun x => x = a ∧ x = b) (El A) := ZF.snd_pair _ _
theorem El_ipiC (A : V) : El (ipiC A) = El A := ZF.snd_pair _ _
theorem El_natC : El natC = ZF.replace ZF.natSet (fun k => ZF.pair tagNat k) := ZF.snd_pair _ _
theorem El_leC (m n : Nat) : El (leC m n) = ZF.sep (fun _ => m ≤ n) (ZF.singleton unitVal) := ZF.snd_pair _ _
theorem El_boolC : El boolC = ZF.upair (boolVal true) (boolVal false) := ZF.snd_pair _ _
theorem El_u32C : El u32C = ZF.sep (fun z => ∃ n : UInt32, z = u32Val n) (ZF.replace ZF.natSet (fun k => ZF.pair tagU32 k)) := ZF.snd_pair _ _
theorem El_idC (A a b : V) : El (idC A a b) = ZF.sep (fun _ => a = b) (ZF.singleton (reflVal a)) := ZF.snd_pair _ _
theorem El_dataC (d : Nat) (ps : List V) (elSet : V) : El (dataC d ps elSet) = elSet := ZF.snd_pair _ _

theorem codeTag_emptyC : codeTag emptyC = tagEmpty := by simp [codeTag, emptyC, ZF.fst_pair]
theorem codeTag_piC (A B) : codeTag (piC A B) = tagPi := by simp [codeTag, piC, ZF.fst_pair]
theorem codeTag_sigmaC (A B) : codeTag (sigmaC A B) = tagSigma := by simp [codeTag, sigmaC, ZF.fst_pair]
theorem codeTag_pathC (A a b) : codeTag (pathC A a b) = tagPath := by simp [codeTag, pathC, ZF.fst_pair]
theorem codeTag_ipiC (A) : codeTag (ipiC A) = tagIPi := by simp [codeTag, ipiC, ZF.fst_pair]
theorem codeTag_natC : codeTag natC = tagNatTy := by simp [codeTag, natC, ZF.fst_pair]
theorem codeTag_leC (m n) : codeTag (leC m n) = tagLeTy := by simp [codeTag, leC, ZF.fst_pair]
theorem codeTag_boolC : codeTag boolC = tagBoolTy := by simp [codeTag, boolC, ZF.fst_pair]
theorem codeTag_u32C : codeTag u32C = tagU32Ty := by simp [codeTag, u32C, ZF.fst_pair]
theorem codeTag_idC (A a b) : codeTag (idC A a b) = tagIdTy := by simp [codeTag, idC, ZF.fst_pair]
theorem codeTag_dataC (d ps elSet) : codeTag (dataC d ps elSet) = tagDataTy := by simp [codeTag, dataC, ZF.fst_pair]

theorem mem_El_piC {A : V} {B : V → V} {v : V} :
    v ∈ El (piC A B) ↔ ∃ f : V → V, (∀ x ∈ El A, f x ∈ El (B x)) ∧ v = lamVal (El A) f := by
  rw [El_piC, ZF.mem_piEl]; rfl

theorem mem_El_sigmaC {A : V} {B : V → V} {v : V} :
    v ∈ El (sigmaC A B) ↔ ∃ x ∈ El A, ∃ y ∈ El (B x), v = pairVal x y := by
  rw [El_sigmaC, ZF.mem_sigmaEl]; rfl

theorem mem_El_pathC {A a b v : V} :
    v ∈ El (pathC A a b) ↔ v ∈ El A ∧ v = a ∧ v = b := by
  rw [El_pathC, ZF.mem_sep]

theorem mem_El_natC {v : V} : v ∈ El natC ↔ ∃ n : Nat, v = natVal n := by
  rw [El_natC, ZF.mem_replace]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨n, rfl⟩ := ZF.mem_natSet.1 hk
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨ZF.natV n, ZF.mem_natSet.2 ⟨n, rfl⟩, rfl⟩

theorem mem_El_leC {m n : Nat} {v : V} : v ∈ El (leC m n) ↔ v = unitVal ∧ m ≤ n := by
  rw [El_leC, ZF.mem_sep, ZF.mem_singleton]

theorem mem_El_boolC {v : V} : v ∈ El boolC ↔ v = boolVal true ∨ v = boolVal false := by
  rw [El_boolC, ZF.mem_upair]

theorem mem_El_u32C {v : V} : v ∈ El u32C ↔ ∃ n : UInt32, v = u32Val n := by
  rw [El_u32C, ZF.mem_sep, ZF.mem_replace]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨n, rfl⟩
    exact ⟨⟨ZF.natV n.toNat, ZF.mem_natSet.2 ⟨n.toNat, rfl⟩, rfl⟩, ⟨n, rfl⟩⟩

theorem mem_El_idC {A a b v : V} : v ∈ El (idC A a b) ↔ v = reflVal a ∧ a = b := by
  rw [El_idC, ZF.mem_sep, ZF.mem_singleton]

theorem piC_congr {A : V} {B B' : V → V} (h : ∀ x ∈ El A, B x = B' x) :
    piC A B = piC A B' := by
  unfold piC; congr 1
  · congr 1; congr 1; exact ZF.graph_congr h
  · apply ZF.ext; intro v; simp only [ZF.mem_piEl]
    constructor <;> rintro ⟨f, hf, rfl⟩
    · exact ⟨f, fun x hx => by rw [← h x hx]; exact hf x hx, rfl⟩
    · exact ⟨f, fun x hx => by rw [h x hx]; exact hf x hx, rfl⟩

theorem sigmaC_congr {A : V} {B B' : V → V} (h : ∀ x ∈ El A, B x = B' x) :
    sigmaC A B = sigmaC A B' := by
  unfold sigmaC; congr 1
  · congr 1; congr 1; exact ZF.graph_congr h
  · apply ZF.ext; intro v; simp only [ZF.mem_sigmaEl]
    constructor <;> rintro ⟨x, hx, y, hy, rfl⟩
    · exact ⟨x, hx, y, by rw [← h x hx]; exact hy, rfl⟩
    · exact ⟨x, hx, y, by rw [h x hx]; exact hy, rfl⟩

theorem piC_inj {A A' : V} {B B' : V → V} (h : piC A B = piC A' B') :
    A = A' ∧ ∀ x ∈ El A, B x = B' x := by
  have h1 := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h).1).2
  exact ⟨h1.1, (ZF.graph_inj h1.2).2⟩

theorem sigmaC_inj {A A' : V} {B B' : V → V} (h : sigmaC A B = sigmaC A' B') :
    A = A' ∧ ∀ x ∈ El A, B x = B' x := by
  have h1 := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h).1).2
  exact ⟨h1.1, (ZF.graph_inj h1.2).2⟩

theorem pathC_inj {A A' a a' b b' : V} (h : pathC A a b = pathC A' a' b') :
    A = A' ∧ a = a' ∧ b = b' := by
  have h1 := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h).1).2
  have h2 := ZF.pair_inj h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem ipiC_inj {A A' : V} (h : ipiC A = ipiC A') : A = A' :=
  (ZF.pair_inj (ZF.pair_inj h).1).2

theorem idC_inj {A A' a a' b b' : V} (h : idC A a b = idC A' a' b') :
    A = A' ∧ a = a' ∧ b = b' := by
  have h1 := ZF.pair_inj (ZF.pair_inj (ZF.pair_inj h).1).2
  have h2 := ZF.pair_inj h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

theorem dataC_inj {d d' : Nat} {ps ps' : List V} {e e' : V}
    (h : dataC d ps e = dataC d' ps' e') : d = d' ∧ ps = ps' ∧ e = e' := by
  have h0 := ZF.pair_inj h
  have h1 := ZF.pair_inj (ZF.pair_inj h0.1).2
  exact ⟨ZF.natV_inj h1.1, listV_inj h1.2, h0.2⟩

/-! ## Layered well-formedness and universes -/

inductive WFLayer (U : V → Prop) (l : Nat) : V → Prop
  | empty : WFLayer U l emptyC
  | nat : WFLayer U l natC
  | le (m n : Nat) : WFLayer U l (leC m n)
  | bool : WFLayer U l boolC
  | u32 : WFLayer U l u32C
  | univ {c} : U c → WFLayer U l c
  | pi {A : V} {B : V → V} :
      WFLayer U l A → (∀ x ∈ El A, WFLayer U l (B x)) → WFLayer U l (piC A B)
  | sigma {A : V} {B : V → V} :
      WFLayer U l A → (∀ x ∈ El A, WFLayer U l (B x)) → WFLayer U l (sigmaC A B)
  | path {A a b : V} :
      WFLayer U l A → a ∈ El A → b ∈ El A → WFLayer U l (pathC A a b)
  | ipi {A : V} : WFLayer U l A → WFLayer U l (ipiC A)
  | idTy {A a b : V} :
      WFLayer U l A → a ∈ El A → b ∈ El A → WFLayer U l (idC A a b)
  | data {d : Nat} {ps : List V} {elSet : V} :
      (∀ p ∈ ps, p ∈ Vt l) → elSet ∈ Vt l → ZF.empty ∉ elSet → WFLayer U l (dataC d ps elSet)

theorem WFLayer.mono {U₁ U₂ : V → Prop} {l₁ l₂ : Nat}
    (hU : ∀ c, U₁ c → U₂ c) (hl : l₁ ≤ l₂) {c : V}
    (hc : WFLayer U₁ l₁ c) : WFLayer U₂ l₂ c := by
  induction hc with
  | empty => exact .empty
  | nat => exact .nat
  | le m n => exact .le m n
  | bool => exact .bool
  | u32 => exact .u32
  | univ hu => exact .univ (hU _ hu)
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | sigma _ _ ihA ihB => exact .sigma ihA ihB
  | path _ ha hb ihA => exact .path ihA ha hb
  | ipi _ ihA => exact .ipi ihA
  | idTy _ ha hb ihA => exact .idTy ihA ha hb
  | data hps hel hne => exact .data (fun p hp => Vt_le hl (hps p hp)) (Vt_le hl hel) hne

/-- Well-formed F1 type codes at universe level `l`. -/
def WF : Nat → V → Prop
  | 0 => WFLayer (fun _ => False) 0
  | l + 1 => WFLayer (fun c =>
      ∃ k : Nat, ∃ (_ : k ≤ l),
        c = ZF.pair (ZF.pair tagUniv (ZF.natV k)) (ZF.sep (WF k) (Vt k))) (l + 1)
termination_by l => l
decreasing_by omega

noncomputable def univEl (l : Nat) : V := ZF.sep (WF l) (Vt l)
noncomputable def univC (l : Nat) : V := ZF.pair (ZF.pair tagUniv (ZF.natV l)) (univEl l)

theorem El_univC (l : Nat) : El (univC l) = univEl l := ZF.snd_pair _ _
theorem codeTag_univC (l : Nat) : codeTag (univC l) = tagUniv := by simp [codeTag, univC, ZF.fst_pair]
theorem mem_El_univC {l : Nat} {c : V} : c ∈ El (univC l) ↔ c ∈ Vt l ∧ WF l c := by
  rw [El_univC, univEl, ZF.mem_sep]

def UnivBelow : Nat → V → Prop
  | 0, _ => False
  | l + 1, c => ∃ k ≤ l, c = univC k

theorem WF_eq_WFLayer (l : Nat) : WF l = WFLayer (UnivBelow l) l := by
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

theorem WF_empty (l : Nat) : WF l emptyC := by rw [WF_eq_WFLayer]; exact .empty
theorem WF_nat (l : Nat) : WF l natC := by rw [WF_eq_WFLayer]; exact .nat
theorem WF_le (l m n : Nat) : WF l (leC m n) := by rw [WF_eq_WFLayer]; exact .le m n
theorem WF_bool (l : Nat) : WF l boolC := by rw [WF_eq_WFLayer]; exact .bool
theorem WF_u32 (l : Nat) : WF l u32C := by rw [WF_eq_WFLayer]; exact .u32

theorem WF_univ {k l : Nat} (h : k < l) : WF l (univC k) := by
  cases l with
  | zero => omega
  | succ l => rw [WF_eq_WFLayer]; exact .univ ⟨k, Nat.lt_succ_iff.1 h, rfl⟩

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

theorem WF_idTy {l : Nat} {A a b : V}
    (hA : WF l A) (ha : a ∈ El A) (hb : b ∈ El A) : WF l (idC A a b) := by
  rw [WF_eq_WFLayer] at *; exact .idTy hA ha hb

theorem WF_data {l d : Nat} {ps : List V} {elSet : V}
    (hps : ∀ p ∈ ps, p ∈ Vt l) (hel : elSet ∈ Vt l) (hne : ZF.empty ∉ elSet) :
    WF l (dataC d ps elSet) := by
  rw [WF_eq_WFLayer]; exact .data hps hel hne

theorem WF_mono {l : Nat} {c : V} (hc : WF l c) : WF (l + 1) c := by
  rw [WF_eq_WFLayer] at hc ⊢
  refine hc.mono (fun x hx => ?_) (Nat.le_succ l)
  cases l with
  | zero => exact False.elim hx
  | succ l =>
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, Nat.le_succ_of_le hk, rfl⟩

theorem WF_le_mono {l l' : Nat} (h : l ≤ l') {c : V} (hc : WF l c) : WF l' c := by
  induction h with
  | refl => exact hc
  | step _ ih => exact WF_mono ih

/-- Any valid type code in the F1 model (up to `U_4`). -/
def TyCode (c : V) : Prop := WF 5 c

theorem TyCode_of_WF {l : Nat} (hl : l ≤ 5) {c : V} (hc : WF l c) : TyCode c :=
  WF_le_mono hl hc

theorem TyCode_ne_empty {c : V} (hc : TyCode c) : c ≠ ZF.empty := by
  rw [TyCode, WF_eq_WFLayer] at hc
  cases hc with
  | univ hu => obtain ⟨_, _, rfl⟩ := hu; exact ZF.pair_ne_empty _ _
  | _ => exact ZF.pair_ne_empty _ _

theorem WF_mem_Vt {l : Nat} (hl : l ≤ 4) {c : V} (hc : WF l c) : c ∈ Vt l := by
  have hL := Vt_level l
  rw [WF_eq_WFLayer] at hc
  induction hc with
  | empty => exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) hL.empty_mem) hL.empty_mem
  | nat =>
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) hL.empty_mem)
      (hL.replace_mem hL.natSet_mem fun k hk =>
        hL.pair_mem (hL.natV_mem _) (hL.trans_mem hk hL.natSet_mem))
  | le m n =>
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) (hL.pair_mem (hL.natV_mem m) (hL.natV_mem n)))
      (hL.sep_mem _ (hL.singleton_mem (hL.pair_mem (hL.natV_mem _) hL.empty_mem)))
  | bool =>
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) hL.empty_mem)
      (hL.upair_mem (hL.pair_mem (hL.natV_mem _) (hL.natV_mem _))
        (hL.pair_mem (hL.natV_mem _) (hL.natV_mem _)))
  | u32 =>
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) hL.empty_mem)
      (hL.sep_mem _ (hL.replace_mem hL.natSet_mem fun k hk =>
        hL.pair_mem (hL.natV_mem _) (hL.trans_mem hk hL.natSet_mem)))
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ l =>
      obtain ⟨k, hk, rfl⟩ := hu
      have hVt : Vt k ∈ Vt (l + 1) :=
        Vt_le (Nat.succ_le_succ hk) (Vt_mem_succ (by omega))
      exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) (hL.natV_mem k)) (hL.sep_mem _ hVt)
  | @pi A B _ _ ihA ihB =>
    have hElA : El A ∈ Vt l := snd_mem_Vt ihA
    have hElB : ∀ x ∈ El A, El (B x) ∈ Vt l := fun x hx => snd_mem_Vt (ihB x hx)
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) (hL.pair_mem ihA (hL.graph_mem hElA ihB)))
      (hL.piEl_mem (hL.natV_mem _) hElA hElB)
  | @sigma A B _ _ ihA ihB =>
    have hElA : El A ∈ Vt l := snd_mem_Vt ihA
    have hElB : ∀ x ∈ El A, El (B x) ∈ Vt l := fun x hx => snd_mem_Vt (ihB x hx)
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) (hL.pair_mem ihA (hL.graph_mem hElA ihB)))
      (hL.sigmaEl_mem (hL.natV_mem _) hElA hElB)
  | @path A a b _ ha hb ihA =>
    have hElA : El A ∈ Vt l := snd_mem_Vt ihA
    exact hL.pair_mem
      (hL.pair_mem (hL.natV_mem _) (hL.pair_mem ihA (hL.pair_mem (hL.trans_mem ha hElA) (hL.trans_mem hb hElA))))
      (hL.sep_mem _ hElA)
  | @ipi A _ ihA =>
    have hElA : El A ∈ Vt l := snd_mem_Vt ihA
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) ihA) hElA
  | @idTy A a b _ ha hb ihA =>
    have hElA : El A ∈ Vt l := snd_mem_Vt ihA
    have haVt : a ∈ Vt l := hL.trans_mem ha hElA
    have hbVt : b ∈ Vt l := hL.trans_mem hb hElA
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) (hL.pair_mem ihA (hL.pair_mem haVt hbVt)))
      (hL.sep_mem _ (hL.singleton_mem (hL.pair_mem (hL.natV_mem _) haVt)))
  | @data d ps elSet hps hel _ =>
    exact hL.pair_mem (hL.pair_mem (hL.natV_mem _) (hL.pair_mem (hL.natV_mem d) (listV_mem_Vt hps))) hel

theorem WF_mem_univC {l : Nat} (hl : l ≤ 4) {c : V} (hc : WF l c) : c ∈ El (univC l) :=
  mem_El_univC.2 ⟨WF_mem_Vt hl hc, hc⟩

theorem WF_of_mem_univC {l : Nat} {c : V} (hc : c ∈ El (univC l)) : WF l c :=
  (mem_El_univC.1 hc).2

theorem El_mem_Vt {l : Nat} (hl : l ≤ 4) {c : V} (hc : WF l c) : El c ∈ Vt l :=
  snd_mem_Vt (WF_mem_Vt hl hc)

theorem mem_Vt_of_mem_El {l : Nat} (hl : l ≤ 4) {c x : V} (hc : WF l c) (hx : x ∈ El c) :
    x ∈ Vt l :=
  (Vt_level l).trans_mem hx (El_mem_Vt hl hc)

theorem TyCode_of_mem_univC {l : Nat} (hl : l ≤ 4) {c : V} (hc : c ∈ El (univC l)) : TyCode c :=
  TyCode_of_WF (by omega) (WF_of_mem_univC hc)

theorem univC_mem_univC {l : Nat} (hl : l + 1 ≤ 4) : univC l ∈ El (univC (l + 1)) :=
  WF_mem_univC hl (WF_univ (Nat.lt_succ_self l))

theorem cumul_univC {l : Nat} (hl : l + 1 ≤ 4) {c : V} (hc : c ∈ El (univC l)) :
    c ∈ El (univC (l + 1)) :=
  WF_mem_univC hl (WF_mono (WF_of_mem_univC hc))

/-! ## Inversion lemmas for well-formed type codes -/

theorem WF_pi_inv {l : Nat} {A : V} {B : V → V} (h : WF l (piC A B)) :
    WF l A ∧ ∀ x ∈ El A, WF l (B x) := by
  rw [WF_eq_WFLayer] at h
  generalize hEq : piC A B = c at h
  cases h with
  | pi hA hB =>
    obtain ⟨rfl, hB'⟩ := piC_inj hEq
    rw [WF_eq_WFLayer]
    exact ⟨hA, fun x hx => by rw [hB' x hx]; exact hB x hx⟩
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨_, _, hU⟩ := hu
      have ht := congrArg codeTag (hEq.trans hU)
      simp only [codeTag_piC, codeTag_univC, tagPi, tagUniv] at ht
      exact absurd (ZF.natV_inj ht) (by decide)
  | _ =>
    have ht := congrArg codeTag hEq
    simp only [codeTag_piC, codeTag_emptyC, codeTag_natC, codeTag_leC, codeTag_boolC, codeTag_u32C,
      codeTag_sigmaC, codeTag_pathC, codeTag_ipiC, codeTag_idC, codeTag_dataC,
      tagPi, tagEmpty, tagNatTy, tagLeTy, tagBoolTy, tagU32Ty, tagSigma, tagPath, tagIPi,
      tagIdTy, tagDataTy] at ht
    exact absurd (ZF.natV_inj ht) (by decide)

theorem WF_sigma_inv {l : Nat} {A : V} {B : V → V} (h : WF l (sigmaC A B)) :
    WF l A ∧ ∀ x ∈ El A, WF l (B x) := by
  rw [WF_eq_WFLayer] at h
  generalize hEq : sigmaC A B = c at h
  cases h with
  | sigma hA hB =>
    obtain ⟨rfl, hB'⟩ := sigmaC_inj hEq
    rw [WF_eq_WFLayer]
    exact ⟨hA, fun x hx => by rw [hB' x hx]; exact hB x hx⟩
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨_, _, hU⟩ := hu
      have ht := congrArg codeTag (hEq.trans hU)
      simp only [codeTag_sigmaC, codeTag_univC, tagSigma, tagUniv] at ht
      exact absurd (ZF.natV_inj ht) (by decide)
  | _ =>
    have ht := congrArg codeTag hEq
    simp only [codeTag_sigmaC, codeTag_emptyC, codeTag_natC, codeTag_leC, codeTag_boolC, codeTag_u32C,
      codeTag_piC, codeTag_pathC, codeTag_ipiC, codeTag_idC, codeTag_dataC,
      tagSigma, tagEmpty, tagNatTy, tagLeTy, tagBoolTy, tagU32Ty, tagPi, tagPath, tagIPi,
      tagIdTy, tagDataTy] at ht
    exact absurd (ZF.natV_inj ht) (by decide)

theorem WF_path_inv {l : Nat} {A a b : V} (h : WF l (pathC A a b)) :
    WF l A ∧ a ∈ El A ∧ b ∈ El A := by
  rw [WF_eq_WFLayer] at h
  generalize hEq : pathC A a b = c at h
  cases h with
  | path hA ha hb =>
    obtain ⟨rfl, rfl, rfl⟩ := pathC_inj hEq
    rw [WF_eq_WFLayer]; exact ⟨hA, ha, hb⟩
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨_, _, hU⟩ := hu
      have ht := congrArg codeTag (hEq.trans hU)
      simp only [codeTag_pathC, codeTag_univC, tagPath, tagUniv] at ht
      exact absurd (ZF.natV_inj ht) (by decide)
  | _ =>
    have ht := congrArg codeTag hEq
    simp only [codeTag_pathC, codeTag_emptyC, codeTag_natC, codeTag_leC, codeTag_boolC, codeTag_u32C,
      codeTag_piC, codeTag_sigmaC, codeTag_ipiC, codeTag_idC, codeTag_dataC,
      tagPath, tagEmpty, tagNatTy, tagLeTy, tagBoolTy, tagU32Ty, tagPi, tagSigma, tagIPi,
      tagIdTy, tagDataTy] at ht
    exact absurd (ZF.natV_inj ht) (by decide)

theorem WF_ipi_inv {l : Nat} {A : V} (h : WF l (ipiC A)) : WF l A := by
  rw [WF_eq_WFLayer] at h
  generalize hEq : ipiC A = c at h
  cases h with
  | ipi hA =>
    have := ipiC_inj hEq; subst this
    rw [WF_eq_WFLayer]; exact hA
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨_, _, hU⟩ := hu
      have ht := congrArg codeTag (hEq.trans hU)
      simp only [codeTag_ipiC, codeTag_univC, tagIPi, tagUniv] at ht
      exact absurd (ZF.natV_inj ht) (by decide)
  | _ =>
    have ht := congrArg codeTag hEq
    simp only [codeTag_ipiC, codeTag_emptyC, codeTag_natC, codeTag_leC, codeTag_boolC, codeTag_u32C,
      codeTag_piC, codeTag_sigmaC, codeTag_pathC, codeTag_idC, codeTag_dataC,
      tagIPi, tagEmpty, tagNatTy, tagLeTy, tagBoolTy, tagU32Ty, tagPi, tagSigma, tagPath,
      tagIdTy, tagDataTy] at ht
    exact absurd (ZF.natV_inj ht) (by decide)

theorem WF_idTy_inv {l : Nat} {A a b : V} (h : WF l (idC A a b)) :
    WF l A ∧ a ∈ El A ∧ b ∈ El A := by
  rw [WF_eq_WFLayer] at h
  generalize hEq : idC A a b = c at h
  cases h with
  | idTy hA ha hb =>
    obtain ⟨rfl, rfl, rfl⟩ := idC_inj hEq
    rw [WF_eq_WFLayer]; exact ⟨hA, ha, hb⟩
  | univ hu =>
    cases l with
    | zero => exact False.elim hu
    | succ _ =>
      obtain ⟨_, _, hU⟩ := hu
      have ht := congrArg codeTag (hEq.trans hU)
      simp only [codeTag_idC, codeTag_univC, tagIdTy, tagUniv] at ht
      exact absurd (ZF.natV_inj ht) (by decide)
  | _ =>
    have ht := congrArg codeTag hEq
    simp only [codeTag_idC, codeTag_emptyC, codeTag_natC, codeTag_leC, codeTag_boolC, codeTag_u32C,
      codeTag_piC, codeTag_sigmaC, codeTag_pathC, codeTag_ipiC, codeTag_dataC,
      tagIdTy, tagEmpty, tagNatTy, tagLeTy, tagBoolTy, tagU32Ty, tagPi, tagSigma, tagPath,
      tagIPi, tagDataTy] at ht
    exact absurd (ZF.natV_inj ht) (by decide)

end LyrenSoundness.F1
