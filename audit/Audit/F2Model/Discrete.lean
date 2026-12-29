import Model.Fib
import Model.Path
import LyrenSoundness.Numbers.Orders
import LyrenSoundness.Numbers.Induction

/-!
# F2 Cubical Sets Model Extension 1: Discrete Presheaves, Polynomial Arithmetic, and Order Types

Constructs discrete fibrant types `discreteC m S` directly inside Kubus's cubical sets model
(`Model.Fib`), proving:

1. **Cubical Discreteness (`discrete_tube_const`, `fib_discreteC`):** in any constant cubical
   presheaf, every `TubeOK` tube is constant in the interval direction, so constant `hcomp`
   (`fun _ _ u0 => u0`) and identity `transp` (`fun _ a0 => a0`) satisfy all 9 `Model.Fib`
   axioms.
2. **Discrete `Nat` with Lyren's polynomial normal-form arithmetic (`natSemC`, `natSem_sameNumber_eq`,
   `natRecSem_recur`):** validates `sameNumber`, `natrec`, Lyren's `recur` rule, and
   constant-tube `hcomp` directly in the cubical sets model.
3. **Order types `x ≤ y` (`leSemC`, `fib_leSemC`):** validates order proof irrelevance
   (`leSem_irr`), `Proves` soundness (`leSem_proves`), `refuted` soundness (`leSem_refuted`),
   `1 ≤ 0` uninhabitability (`leSem_10_empty`), and `hcomp` on orders directly in the cubical
   sets model.

Zero `sorry`, standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace Audit.F2Model

open Model ZFSet

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Constant Kripke values and discrete cubical presheaves -/

/-- Constant Kripke value carrying `x : V` at every restriction. -/
def constKV (m : ℕ) (x : V) : V := mkKV m fun _ _ => x

@[simp] theorem res_constKV {k m : ℕ} (h : Hom k m) (x : V) :
    res h (constKV m x) = constKV k x := by
  simp [constKV]

theorem isKV_constKV (m : ℕ) (x : V) : IsKV m (constKV m x) := isKV_mkKV _

theorem constKV_inj {m : ℕ} {x y : V} (h : constKV m x = constKV m y) : x = y := by
  have := congrArg (here m) h
  simpa [constKV] using this

/-- Shape tag for discrete types (fresh above `tHcompU = 8`). -/
def tDiscrete : ℕ := 100

/-- Elements of the discrete presheaf on set `S` at stage `k`. -/
def discreteEl (k : ℕ) (S : V) : V := range fun x : ↥S => constKV k x.1

theorem mem_discreteEl {k : ℕ} {S v : V} :
    v ∈ discreteEl k S ↔ ∃ x ∈ S, v = constKV k x := by
  simp only [discreteEl, mem_range, Subtype.exists]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

def discreteHc (k : ℕ) (S : V) : V :=
  hcGraph k (fun n _ => discreteEl n S) (fun _ _ u0 => u0)

def discreteTr : (k : ℕ) → V → V
  | 0, _ => ∅
  | n + 1, S => trGraph n (discreteEl n S) (fun _ a0 => a0)

def discreteDatum (k : ℕ) (S : V) : V :=
  quad (tagZ tDiscrete S) (discreteEl k S) (discreteTr k S) (discreteHc k S)

/-- Discrete fibrant type code on a ZF set `S : V` at stage `m`. -/
def discreteC (m : ℕ) (S : V) : V := mkKV m fun k _ => discreteDatum k S

@[simp] theorem El_discreteC {k m : ℕ} (S : V) (f : Hom k m) :
    El (discreteC m S) f = discreteEl k S := by
  simp [discreteC, discreteDatum]

@[simp] theorem res_discreteC {k m : ℕ} (h : Hom k m) (S : V) :
    res h (discreteC m S) = discreteC k S := by
  simp [discreteC]

theorem hcompAt_discreteC {k m : ℕ} (S : V) (f : Hom k m) {φ : Cof k} {u : Tube k} {u0 : V}
    (hu : ∀ n (h : Hom n k) r, (φ.restr h).holds → u n h r ∈ discreteEl n S)
    (hu0 : u0 ∈ discreteEl k S) :
    hcompAt (discreteC m S) f φ u u0 = u0 := by
  unfold hcompAt
  simp only [discreteC, discreteDatum, hcG_mkKV, π2π2π2_quad, discreteHc]
  exact apZ_hcGraph (E := fun n _ => discreteEl n S) (fun _ _ b => b) hu hu0

theorem transpAt_discreteC {n m : ℕ} (S : V) (f : Hom (n + 1) m) {φ : Cof n} {a0 : V}
    (ha : a0 ∈ discreteEl n S) :
    transpAt (discreteC m S) f φ a0 = a0 := by
  unfold transpAt
  simp only [discreteC, discreteDatum, trG_mkKV, π1π2π2_quad, discreteTr]
  exact apZ_trGraph (E0 := discreteEl n S) (fun _ b => b) ha

private theorem lastVar_restr_endpt (k : ℕ) (r : DM k) :
    (lastVar k).restr (Hom.endpt k r) = r := by
  ext p
  simp [lastVar, DM.restr_fn, Hom.app_snoc, Hom.endpt]

/-- **Cubical Discreteness Theorem:** in any discrete presheaf `discreteC m S`, every
    `TubeOK` tube on a face `φ` is constant in the interval direction, so at `r = 1` it
    equals the base `u0` whenever `φ` holds. -/
theorem discrete_tube_const {k m : ℕ} {S : V} {f : Hom k m} {φ : Cof k} {u : Tube k} {u0 : V}
    (hφ : φ.IsCof) (hu0 : u0 ∈ El (discreteC m S) f)
    (ht : TubeOK (discreteC m S) f φ u u0) (hh : φ.holds) :
    u k (Hom.id k) (DM.one k) = u0 := by
  have hwk : (φ.restr (Hom.wk k)).holds := hφ.holds_restr hh (Hom.wk k)
  have hwMem : u (k + 1) (Hom.wk k) (lastVar k) ∈ discreteEl (k + 1) S := by
    have := ht.mem (k + 1) (Hom.wk k) (lastVar k) hwk
    simpa [El_discreteC] using this
  obtain ⟨x, -, hwx⟩ := mem_discreteEl.1 hwMem
  have hc0 := ht.coh (k + 1) (Hom.wk k) (lastVar k) hwk k (Hom.endpt k (DM.zero k))
  have hc1 := ht.coh (k + 1) (Hom.wk k) (lastVar k) hwk k (Hom.endpt k (DM.one k))
  rw [Hom.wk_comp_endpt, lastVar_restr_endpt, hwx, res_constKV] at hc0 hc1
  have h01 : u k (Hom.id k) (DM.one k) = u k (Hom.id k) (DM.zero k) := by
    rw [← hc1, hc0]
  have hbase : u k (Hom.id k) (DM.zero k) = res (Hom.id k) u0 :=
    ht.base k (Hom.id k) (by rwa [hφ.restr_id])
  obtain ⟨x0, -, rfl⟩ := mem_discreteEl.1 (by simpa [El_discreteC] using hu0)
  rw [h01, hbase, res_constKV]

/-- Every discrete presheaf `discreteC m S` is a lawful fibrant cubical type (`Model.Fib`). -/
theorem fib_discreteC (m : ℕ) (S : V) : Fib (discreteC m S) m where
  kv := isKV_mkKV _
  elKV _ _ _ hv := by
    obtain ⟨x, -, rfl⟩ := mem_discreteEl.1 (by simpa using hv)
    exact isKV_constKV _ x
  elRes _ _ _ hv _ h := by
    obtain ⟨x, hx, rfl⟩ := mem_discreteEl.1 (by simpa using hv)
    simpa using mem_discreteEl.2 ⟨x, hx, rfl⟩
  hcMem _ f _ _ _ _ hu0 ht := by
    rw [El_discreteC] at hu0 ⊢
    rw [hcompAt_discreteC S f (fun n h r hh => by simpa using ht.mem n h r hh) hu0]
    exact hu0
  hcFace _ f _ _ _ hφ hu0 ht hh := by
    rw [hcompAt_discreteC S f (fun n h r hh => by simpa using ht.mem n h r hh) (by simpa using hu0)]
    exact (discrete_tube_const hφ hu0 ht hh).symm
  hcRes k f φ u u0 _ hu0 ht n h := by
    have hu0' : u0 ∈ discreteEl k S := by simpa [El_discreteC] using hu0
    have hL : hcompAt (discreteC m S) f φ u u0 = u0 :=
      hcompAt_discreteC S f (fun n' g r hh => by simpa [El_discreteC] using ht.mem n' g r hh) hu0'
    obtain ⟨x, hx, rfl⟩ := mem_discreteEl.1 hu0'
    have hres : res h (constKV k x) ∈ discreteEl n S := by
      rw [res_constKV]; exact mem_discreteEl.2 ⟨x, hx, rfl⟩
    have hR : hcompAt (discreteC m S) (f.comp h) (φ.restr h) (u.restr h) (res h (constKV k x)) =
        res h (constKV k x) :=
      hcompAt_discreteC S (f.comp h)
        (fun n' g r hh => by
          have := ht.mem n' (h.comp g) r (by rwa [← Cof.restr_restr])
          simpa [El_discreteC, Tube.restr] using this)
        hres
    rw [hL, hR]
  trMem _ f _ _ _ _ ha := by
    rw [El_discreteC] at ha ⊢
    rw [transpAt_discreteC S f ha]
    exact ha
  trFace _ f _ _ _ _ ha _ :=
    transpAt_discreteC S f (by simpa using ha)
  trRes n f φ a0 _ _ ha k h := by
    have ha' : a0 ∈ discreteEl n S := by simpa [El_discreteC] using ha
    have hL : transpAt (discreteC m S) f φ a0 = a0 := transpAt_discreteC S f ha'
    obtain ⟨x, hx, rfl⟩ := mem_discreteEl.1 ha'
    have hres : res h (constKV n x) ∈ discreteEl k S := by
      rw [res_constKV]; exact mem_discreteEl.2 ⟨x, hx, rfl⟩
    have hR : transpAt (discreteC m S) (f.comp (Hom.lift h)) (φ.restr h) (res h (constKV n x)) =
        res h (constKV n x) :=
      transpAt_discreteC S (f.comp (Hom.lift h)) hres
    rw [hL, hR]

/-- Every path in a discrete type is strictly constant and has equal endpoints. -/
theorem discrete_path_const {m : ℕ} {S a0 a1 p : V}
    (ha0 : IsKV m a0) (ha1 : IsKV m a1)
    (hp : p ∈ El (pathC m (discreteC (m + 1) S) a0 a1) (Hom.id m)) :
    a0 = a1 ∧ p = pathOfLine m (res (Hom.wk m) a0) := by
  simp only [El_pathC, pathElSet, mem_pathEl, res_discreteC, El_discreteC, Hom.lift_id] at hp
  obtain ⟨line, hline, rfl, h0, h1⟩ := hp
  obtain ⟨x, -, rfl⟩ := mem_discreteEl.1 hline
  simp only [res_constKV, res_id ha0, res_id ha1] at h0 h1
  have ha : a0 = a1 := by rw [← h0, ← h1]
  have hwk : res (Hom.wk m) a0 = constKV (m + 1) x := by rw [← h0, res_constKV]
  exact ⟨ha, by rw [hwk]⟩

/-! ## Discrete `Nat`, polynomial normal forms, and `recur` in the cubical sets model -/

/-- The ZF set of natural numbers `{natZ n | n : ℕ}`. -/
def natSet : V := range fun n : ℕ => natZ n

/-- The discrete cubical `Nat` type at stage `m`. -/
def natSemC (m : ℕ) : V := discreteC m natSet

theorem fib_natSemC (m : ℕ) : Fib (natSemC m) m := fib_discreteC m natSet

/-- Semantic natural number `n` at stage `m`. -/
def natVal (m n : ℕ) : V := constKV m (natZ n)

theorem natVal_mem (m n : ℕ) {k : ℕ} (f : Hom k m) : natVal k n ∈ El (natSemC m) f := by
  rw [natSemC, El_discreteC, mem_discreteEl]
  exact ⟨natZ n, mem_range.2 ⟨n, rfl⟩, rfl⟩

/-- **Polynomial normal-form soundness in the cubical sets model:**
    two Lyren numeric expressions that convert via `sameNumber` denote the exact same
    cubical element of `natSemC m` at every valuation respecting conversion. -/
theorem natSem_sameNumber_eq {α : Type} {conv : α → α → Bool} {ρ : α → ℕ}
    (hc : LyrenSoundness.Respects conv ρ) {x y : LyrenSoundness.Num α}
    (h : LyrenSoundness.sameNumber conv x y = true) (m : ℕ) :
    natVal m (x.value ρ) = natVal m (y.value ρ) := by
  rw [LyrenSoundness.sameNumber_eq hc h]

/-- Semantic `nat` induction (`natrec`), validating both standard β-rules and Lyren's `recur` rule. -/
def natRecSem (z : V) (s : ℕ → V → V) : ℕ → V
  | 0 => z
  | n + 1 => s n (natRecSem z s n)

/-- Lyren's `recur` rule (`Numbers/Induction.lean`): `natrec` on `x + k` steps through the
    trailing numeral `k` strictly on the nose in the cubical sets model. -/
theorem natRecSem_recur (z : V) (s : ℕ → V → V) (x : ℕ) :
    ∀ k : ℕ, natRecSem z s (x + k) =
      Nat.rec (natRecSem z s x) (fun j ih => s (x + j) ih) k
  | 0 => rfl
  | k + 1 => by
    show natRecSem z s ((x + k) + 1) = s (x + k) _
    rw [natRecSem, natRecSem_recur z s x k]

/-! ## Order types `x ≤ y`, proof irrelevance, `Proves`, and `refuted` in the cubical sets model -/

/-- The unique witness of a true order at stage `m`. -/
def orderWitness (m : ℕ) : V := constKV m ∅

/-- Semantic order type `a ≤ b` at stage `m`: `{∅}` when `a ≤ b`, `∅` otherwise. -/
def leSemC (m a b : ℕ) : V := discreteC m (if a ≤ b then ({∅} : V) else ∅)

theorem fib_leSemC (m a b : ℕ) : Fib (leSemC m a b) m := fib_discreteC m _

/-- **Order proof irrelevance (`leIrr`) in the cubical sets model:**
    any two proofs of `a ≤ b` are strictly equal at every stage. -/
theorem leSem_irr {k m a b : ℕ} {f : Hom k m} {p q : V}
    (hp : p ∈ El (leSemC m a b) f) (hq : q ∈ El (leSemC m a b) f) : p = q := by
  rw [leSemC, El_discreteC, mem_discreteEl] at hp hq
  split_ifs at hp hq with hab
  · obtain ⟨x, hx, rfl⟩ := hp; obtain ⟨y, hy, rfl⟩ := hq
    rw [ZFSet.mem_singleton] at hx hy; subst hx; subst hy; rfl
  · obtain ⟨x, hx, -⟩ := hp; exact absurd hx (ZFSet.notMem_empty x)

/-- **`Proves` soundness in the cubical sets model:** every order derived by Lyren's order
    rules (`refl`, `bound`, `add`, `mul`, `scale`) is inhabited by `orderWitness m`. -/
theorem leSem_proves {α : Type} {conv : α → α → Bool} {ρ : α → ℕ}
    (hc : LyrenSoundness.Respects conv ρ) {x y : LyrenSoundness.Num α}
    (hp : LyrenSoundness.Proves conv [] x y) (m : ℕ) :
    orderWitness m ∈ El (leSemC m (x.value ρ) (y.value ρ)) (Hom.id m) := by
  have hle : x.value ρ ≤ y.value ρ := LyrenSoundness.Proves.sound hc (by intro _ h; simp at h) hp
  rw [leSemC, El_discreteC, mem_discreteEl, if_pos hle]
  exact ⟨∅, ZFSet.mem_singleton.2 rfl, rfl⟩

/-- **`refuted` soundness in the cubical sets model:** every order refuted by Lyren's
    refutation rule denotes the empty cubical type (justifying `leRefute` into any type). -/
theorem leSem_refuted {α : Type} {conv : α → α → Bool} {ρ : α → ℕ}
    (hc : LyrenSoundness.Respects conv ρ) {x y : LyrenSoundness.Num α}
    (hr : LyrenSoundness.refuted conv x y = true) {k m : ℕ} (f : Hom k m) (v : V) :
    v ∉ El (leSemC m (x.value ρ) (y.value ρ)) f := by
  have hnot : ¬ (x.value ρ ≤ y.value ρ) := LyrenSoundness.refuted_sound hc hr
  rw [leSemC, El_discreteC, mem_discreteEl, if_neg hnot]
  rintro ⟨w, hw, -⟩; exact ZFSet.notMem_empty w hw

/-- `1 ≤ 0` is strictly uninhabited in the cubical sets model. -/
theorem leSem_10_empty {k m : ℕ} (f : Hom k m) (v : V) : v ∉ El (leSemC m 1 0) f := by
  rw [leSemC, El_discreteC, mem_discreteEl, if_neg (by omega)]
  rintro ⟨w, hw, -⟩; exact ZFSet.notMem_empty w hw

/--
info: 'Audit.F2Model.fib_discreteC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fib_discreteC

/--
info: 'Audit.F2Model.natSem_sameNumber_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms natSem_sameNumber_eq

/--
info: 'Audit.F2Model.leSem_irr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms leSem_irr

/--
info: 'Audit.F2Model.leSem_proves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms leSem_proves

/--
info: 'Audit.F2Model.leSem_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms leSem_refuted

end

end Audit.F2Model
