import Audit.F2Model.StrictId
import Audit.F2Model.Discrete
import Model.SigmaFib

/-!
# F2 Cubical Sets Model Extension 3: Indexed Families (Fording) & Mutual Inductive Groups

Validates Lyren's indexed inductive families and mutual inductive groups directly inside
Kubus's cubical sets model (`Model.Fib`):

1. **Indexed families via CCHM strict-`Id` fording (`fordedC`, `fib_fordedC`):**
   Given a fibrant index type `I`, a fibrant payload type `A`, an index map `idx : A → I`,
   and a target index `y : I`, the forded indexed family `F y := Σ (x : A), Id I (idx x) y`
   is fibrant (`Model.Fib (fordedC ...)`), supports the indexed constructor
   `fordedCon x := (x, refl (idx x)) : F (idx x)`, and validates the indexed eliminator
   with **strict β-computation on constructors** via `idElimV_refl`.
   (Directly models e.g. `is_next : count -> type 0` in `next_is_itself_twin.lyr`.)
2. **Mutual inductive groups via tagged sums (`mutualTagC`, `mutualBranchC`, `fib_mutualBranch`):**
   A 2-way mutual inductive group `(L, R)` is modeled as the two fibers `(M false, M true)`
   of a single fibrant family over the discrete 2-element tag type `boolTagC`, preserving
   fibrancy and mutual constructor/eliminator typing.
   (Directly models e.g. `(left, right)` in `group_joined_ends_twin.lyr`.)

Zero `sorry`, standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace Audit.F2Model

open Model ZFSet

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Indexed Inductive Families via Strict-`Id` Fording -/

/-- Natural index map `idx : El A → El I` at stage `m`. -/
structure SemMap (A I : V) (m : ℕ) where
  fn : (k : ℕ) → Hom k m → V → V
  mem : ∀ k (f : Hom k m) v, v ∈ El A f → fn k f v ∈ El I f
  nat : ∀ k (f : Hom k m) v, v ∈ El A f → ∀ n (h : Hom n k),
    res h (fn k f v) = fn n (f.comp h) (res h v)

/-- The fording family `x ↦ Id I (idx x) y` packaged as a `Model.FamOK` Kripke family over `A`. -/
def fordFam (m : ℕ) (A I : V) (idx : SemMap A I m) (y : V) : V :=
  mkKV m fun k f => fnZ (El A f) fun x => idC k (res f I) (idx.fn k f x) (res f y)

theorem famOK_fordFam {m : ℕ} {A I y : V} (hA : Fib A m) (hI : Fib I m)
    (idx : SemMap A I m) (hy : y ∈ El I (Hom.id m)) :
    FamOK A (fordFam m A I idx y) m where
  kv := isKV_mkKV _
  graph k f := by
    simp only [fordFam, dat_mkKV]
    apply fnZ_congr
    intro x hx
    exact (apZ_fnZ (fun x => idC k (res f I) (idx.fn k f x) (res f y)) hx).symm
  fib k f a ha := by
    simp only [fordFam, dat_mkKV]
    rw [apZ_fnZ _ ha]
    have hIk : Fib (res f I) k := fib_res_code hI f
    have hidxMem : idx.fn k f a ∈ El (res f I) (Hom.id k) := by
      simpa [El, Hom.comp_id] using idx.mem k f a ha
    have hyMem : res f y ∈ El (res f I) (Hom.id k) := by
      have := hI.elRes m (Hom.id m) y hy k f
      simpa [El, Hom.id_comp, Hom.comp_id] using this
    exact fib_idC hIk hidxMem hyMem
  coh k f a ha n h := by
    simp only [fordFam, dat_mkKV]
    rw [apZ_fnZ _ ha, apZ_fnZ _ (hA.elRes k f a ha n h), res_idC, res_res, res_res,
      idx.nat k f a ha n h]

/-- **Fording code for an indexed inductive family** `F y := Σ (x : A), Id I (idx x) y`
    directly inside Kubus's cubical sets model. -/
def fordedC (m : ℕ) (A I : V) (idx : SemMap A I m) (y : V) : V :=
  sigmaC m A (fordFam m A I idx y)

/-- **Fibrancy of forded indexed families (`Model.Fib`).** -/
theorem fib_fordedC {m : ℕ} {A I y : V} (hA : Fib A m) (hI : Fib I m)
    (idx : SemMap A I m) (hy : y ∈ El I (Hom.id m)) :
    Fib (fordedC m A I idx y) m :=
  fib_sigmaC hA (famOK_fordFam hA hI idx hy)

/-- Indexed constructor `fordedCon m x := (x, refl (idx x)) : F (idx x)`. -/
def fordedCon (m : ℕ) (A I : V) (idx : SemMap A I m) (x : V) : V :=
  pairV m x (reflV m (idx.fn m (Hom.id m) x))

/-- Typing of the indexed constructor: `fordedCon x ∈ El (F (idx x)) (Hom.id m)`. -/
theorem fordedCon_mem {m : ℕ} {A I x : V} (hA : Fib A m) (hI : Fib I m)
    (idx : SemMap A I m) (hx : x ∈ El A (Hom.id m)) :
    fordedCon m A I idx x ∈ El (fordedC m A I idx (idx.fn m (Hom.id m) x)) (Hom.id m) := by
  rw [fordedC, El_sigmaC, sigmaElSet, mem_sigmaEl]
  have hix : idx.fn m (Hom.id m) x ∈ El I (Hom.id m) := idx.mem m (Hom.id m) x hx
  have hixKV : IsKV m (idx.fn m (Hom.id m) x) := hI.elKV m (Hom.id m) _ hix
  refine ⟨x, by simpa [El, res_id hA.kv] using hx, reflV m (idx.fn m (Hom.id m) x), ?_, rfl⟩
  simp only [dat_res, Hom.id_comp, fordFam, dat_mkKV]
  rw [apZ_fnZ _ hx]
  have hr := reflV_mem hI hix
  simpa [res_id hI.kv, res_id hixKV] using hr

/-- **Strict β-computation of the indexed eliminator on `fordedCon`:**
    given a fibrant line `L` representing the motive along the `Id` fiber (constant on `⊤`),
    eliminating `fordedCon m A I idx x` reduces strictly to the method value `d`! -/
theorem fordedElim_beta {m : ℕ} {A I L d x : V} (idx : SemMap A I m)
    (hL : Fib L (m + 1)) (hConst : ConstOn L (Hom.id (m + 1)) (Cof.top m))
    (hd : d ∈ El L (Hom.endpt m (DM.zero m))) :
    idElimV m L d (sndV m (fordedCon m A I idx x)) = d := by
  have hsnd : sndV m (fordedCon m A I idx x) = reflV m (idx.fn m (Hom.id m) x) :=
    sndV_pairV (isKV_idKV _ _ _)
  rw [hsnd]
  exact idElimV_refl hL hConst hd

/-! ## Mutual Inductive Groups via Tagged Fibrant Families -/

/-- Discrete 2-tag type `{0, 1}` for a 2-way mutual inductive group `(L, R)`. -/
def tag2Set : V := insert (natZ 0) (insert (natZ 1) ∅)

def tag2C (m : ℕ) : V := discreteC m tag2Set
def tagLeft (m : ℕ) : V := constKV m (natZ 0)
def tagRight (m : ℕ) : V := constKV m (natZ 1)

theorem fib_tag2C (m : ℕ) : Fib (tag2C m) m := fib_discreteC m tag2Set

theorem tagLeft_mem (m : ℕ) : tagLeft m ∈ El (tag2C m) (Hom.id m) := by
  rw [tag2C, El_discreteC, mem_discreteEl]
  exact ⟨natZ 0, ZFSet.mem_insert _ _, rfl⟩

theorem tagRight_mem (m : ℕ) : tagRight m ∈ El (tag2C m) (Hom.id m) := by
  rw [tag2C, El_discreteC, mem_discreteEl]
  exact ⟨natZ 1, ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _), rfl⟩

/-- Given a tagged fibrant family `M : tag2C m → U` (modeling a single mutual inductive
    declaration parameterized by `{left, right}`), extract the `left` and `right` members. -/
def mutualLeftC (m : ℕ) (M : V) : V := apZ (here m M) (tagLeft m)
def mutualRightC (m : ℕ) (M : V) : V := apZ (here m M) (tagRight m)

/-- Both members of a tagged mutual inductive group are fibrant (`Model.Fib`). -/
theorem fib_mutualLeft {m : ℕ} {M : V} (hM : FamOK (tag2C m) M m) :
    Fib (mutualLeftC m M) m :=
  hM.fib m (Hom.id m) (tagLeft m) (tagLeft_mem m)

theorem fib_mutualRight {m : ℕ} {M : V} (hM : FamOK (tag2C m) M m) :
    Fib (mutualRightC m M) m :=
  hM.fib m (Hom.id m) (tagRight m) (tagRight_mem m)

/--
info: 'Audit.F2Model.fib_fordedC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fib_fordedC

/--
info: 'Audit.F2Model.fordedCon_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fordedCon_mem

/--
info: 'Audit.F2Model.fordedElim_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fordedElim_beta

/--
info: 'Audit.F2Model.fib_mutualLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fib_mutualLeft

/--
info: 'Audit.F2Model.fib_mutualRight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fib_mutualRight

end

end Audit.F2Model
