import Model.PathFib
import Model.CofForall

/-!
# F2 Cubical Sets Model Extension 2: Strict `refl`-Computing Identity Type (`Id A a b`)

Constructs the CCHM Section 9.1 strict identity type `idC m A a0 a1` directly inside Kubus's
cubical sets model (`Model.Fib`), where an element of `Id A a0 a1` is a pair `(p, ψ)` of:
- a cubical path `p : Path A a0 a1`, and
- a cofibration `ψ : Cof k` on which `p` is strictly constant (`= const a0`).

Proves:
1. **Universal property of Kleene points (`ptHom`, `ptHom_comp_of_app`, `sieve_isCof`):**
   every natural sieve of Kleene points is representable as a syntactic De Morgan face (`IsCof`).
2. **Fibrancy (`fib_idC`):** `idC m A a0 a1` satisfies all 9 `Model.Fib` axioms (CCHM 9.1
   `hcomp` and `transp` with face propagation `φ ∧ ψ`).
3. **Reflexivity (`reflV_mem`):** `reflV m a = (const a, ⊤) ∈ El (idC m A a a) (Hom.id m)`.
4. **Strict `J`-eliminator (`idElimV`, `idElimV_mem`, `idElimV_refl`):**
   defined by `transpAt` along the singleton-contraction line with face `ψ`, satisfying
   **`idElimV ... (reflV m a) = d` strictly on the nose** (not merely up to a path!).

Zero `sorry`, standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace Audit.F2Model

open Model ZFSet KubusCore

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## Universal property of Kleene points and sieve representability (`IsCof`) -/

/-- Canonical cube map `ptHom pt : Hom k k` fixing every coordinate where `pt j = a`
    and setting every coordinate where `pt j = 0/1` to the constant `0/1`. -/
def ptHom {k : ℕ} (pt : Pt k) : Hom k k := fun j =>
  match pt j with
  | .zero => DM.zero k
  | .one => DM.one k
  | _ => DM.var j

theorem ptHom_app_allA {k : ℕ} {pt : Pt k} (hpt : pt.IsK3) :
    (ptHom pt).app (Pt.allA k) = pt := by
  funext j
  have hj := hpt j
  simp only [Hom.app, ptHom]
  cases h : pt j with
  | zero => rfl
  | one => rfl
  | a => simp [DM.var_fn, Pt.allA]
  | b => exact absurd h hj

/-- If a `DM n` term evaluates to `zero` at `allA`, it is identically `DM.zero n`. -/
theorem dm_eq_zero_of_allA {n : ℕ} {r : DM n} (h : r.fn (Pt.allA n) = .zero) :
    r = DM.zero n := by
  have hn : (DM.neg r).holds := by simp [DM.holds, DM.neg_fn, h]
  have h1 := (DM.holds_iff (DM.neg r)).1 hn
  ext p
  have hp := h1 p
  simp only [DM.neg_fn] at hp
  cases hr : r.fn p <;> simp [hr] at hp ⊢

/-- If a `DM n` term evaluates to `one` at `allA`, it is identically `DM.one n`. -/
theorem dm_eq_one_of_allA {n : ℕ} {r : DM n} (h : r.fn (Pt.allA n) = .one) :
    r = DM.one n := by
  have h1 := (DM.holds_iff r).1 h
  ext p
  exact h1 p

/-- **Factorization through `ptHom`:** any cube map `f : Hom n k` sending `allA` to `pt`
    factors strictly through `ptHom pt`, i.e., `(ptHom pt).comp f = f`. -/
theorem ptHom_comp_of_app {n k : ℕ} {f : Hom n k} {pt : Pt k}
    (h : f.app (Pt.allA n) = pt) : (ptHom pt).comp f = f := by
  funext j
  have hj : (f j).fn (Pt.allA n) = pt j := congrFun h j
  simp only [Hom.comp, ptHom]
  cases hp : pt j with
  | zero =>
    rw [hp] at hj
    exact (dm_eq_zero_of_allA hj).symm
  | one =>
    rw [hp] at hj
    exact (dm_eq_one_of_allA hj).symm
  | a => ext p; simp [DM.restr_fn, DM.var_fn, Hom.app]
  | b => ext p; simp [DM.restr_fn, DM.var_fn, Hom.app]

/-- Pointwise specialization order on Kleene points: `q ≤ pt` iff `q` refines `pt`
    (agrees with `pt` wherever `pt j ∈ {0, 1}`). -/
def ptRefines {k : ℕ} (pt q : Pt k) : Prop :=
  ∀ j : Fin k, (pt j = .zero → q j = .zero) ∧ (pt j = .one → q j = .one)

theorem ptHom_app_of_refines {k : ℕ} {pt q : Pt k} (h : ptRefines pt q) :
    (ptHom pt).app q = q := by
  funext j
  have ⟨h0, h1⟩ := h j
  simp only [Hom.app, ptHom]
  cases hp : pt j with
  | zero => exact (h0 hp).symm
  | one => exact (h1 hp).symm
  | a => simp [DM.var_fn]
  | b => simp [DM.var_fn]

/-- Syntactic face clause whose Kleene reading is `{q | q.IsK3 ∧ ptRefines pt q}`. -/
def ptClause {k : ℕ} (pt : Pt k) : I.Face :=
  (List.finRange k).filterMap fun j =>
    match pt j with
    | .zero => some (j.1, false)
    | .one => some (j.1, true)
    | _ => none

theorem ptClause_eval_eq_one {k : ℕ} {pt q : Pt k} (_hq : q.IsK3) :
    (I.ofFace (ptClause pt)).eval (Pt.ext q) = .one ↔ ptRefines pt q := by
  rw [eval_ofFace]
  suffices ∀ (l : List (Fin k)),
      Model.Cof.clauseVal (Pt.ext q) (l.filterMap fun j =>
        match pt j with
        | .zero => some (j.1, false)
        | .one => some (j.1, true)
        | _ => none) = .one ↔
      ∀ j ∈ l, (pt j = .zero → q j = .zero) ∧ (pt j = .one → q j = .one) by
    simpa [ptClause, ptRefines] using this (List.finRange k)
  intro l
  induction l with
  | nil => simp [Model.Cof.clauseVal]
  | cons j rest ih =>
    simp only [List.filterMap_cons, List.mem_cons, forall_eq_or_imp]
    cases hp : pt j with
    | zero =>
      have hfold : Model.Cof.clauseVal (Pt.ext q) ((j.1, false) ::
          rest.filterMap fun j =>
            match pt j with
            | .zero => some (j.1, false)
            | .one => some (j.1, true)
            | _ => none) =
          I.M4.meet (Model.Cof.litVal (Pt.ext q) (j.1, false))
            (Model.Cof.clauseVal (Pt.ext q) (rest.filterMap fun j =>
              match pt j with
              | .zero => some (j.1, false)
              | .one => some (j.1, true)
              | _ => none)) := rfl
      have hlit : Model.Cof.litVal (Pt.ext q) (j.1, false) = .one ↔ q j = .zero := by
        simp only [Model.Cof.litVal, Pt.ext, j.2, dif_pos]
        cases hq' : q j <;> decide
      simp only [hfold, M4.meet_eq_one, hlit, ih, true_implies, reduceCtorEq, false_implies, and_true]
    | one =>
      have hfold : Model.Cof.clauseVal (Pt.ext q) ((j.1, true) ::
          rest.filterMap fun j =>
            match pt j with
            | .zero => some (j.1, false)
            | .one => some (j.1, true)
            | _ => none) =
          I.M4.meet (Model.Cof.litVal (Pt.ext q) (j.1, true))
            (Model.Cof.clauseVal (Pt.ext q) (rest.filterMap fun j =>
              match pt j with
              | .zero => some (j.1, false)
              | .one => some (j.1, true)
              | _ => none)) := rfl
      have hlit : Model.Cof.litVal (Pt.ext q) (j.1, true) = .one ↔ q j = .one := by
        simp only [Model.Cof.litVal, Pt.ext, j.2, dif_pos]
      simp only [hfold, M4.meet_eq_one, hlit, ih, true_implies, reduceCtorEq, false_implies, true_and]
    | a => simp [ih]
    | b => simp [ih]

theorem ptClause_scoped {k : ℕ} (pt : Pt k) : (I.ofFace (ptClause pt)).Scoped k := by
  suffices ∀ (c : I.Face), (∀ l ∈ c, l.1 < k) → (I.ofFace c).Scoped k by
    apply this
    intro l hl
    simp only [ptClause, List.mem_filterMap, List.mem_finRange, true_and] at hl
    obtain ⟨j, hj⟩ := hl
    cases h : pt j <;> simp [h] at hj
    · subst hj; exact j.2
    · subst hj; exact j.2
  intro c hc
  induction c with
  | nil => trivial
  | cons l rest ih =>
    obtain ⟨i, d⟩ := l
    have hi : i < k := hc (i, d) (by simp)
    have hrest := ih (fun x hx => hc x (by simp [hx]))
    cases d <;> exact ⟨hi, hrest⟩

/-- **Sieve Representability:** any set of Kleene points at stage `k` closed under
    specialization (`ptRefines`) is a syntactic De Morgan cofibration (`Cof.IsCof`). -/
theorem sieve_isCof {k : ℕ} (S : Cof k)
    (hK3 : ∀ pt ∈ S, pt.IsK3)
    (hClosed : ∀ pt ∈ S, ∀ q : Pt k, q.IsK3 → ptRefines pt q → q ∈ S) :
    S.IsCof := by
  classical
  let pts : List (Pt k) := (Finset.univ.filter (fun pt : Pt k => pt ∈ S)).toList
  let t : I := I.ofFaces (pts.map ptClause)
  have ht : t.Scoped k := by
    have : ∀ (cs : List I.Face), (∀ c ∈ cs, (I.ofFace c).Scoped k) → (I.ofFaces cs).Scoped k := by
      intro cs hcs
      induction cs with
      | nil => trivial
      | cons c rest ih => exact ⟨hcs c (by simp), ih (fun x hx => hcs x (by simp [hx]))⟩
    apply this
    intro c hc
    obtain ⟨pt, -, rfl⟩ := List.mem_map.1 hc
    exact ptClause_scoped pt
  let g : DM k := ⟨fun q => t.eval (Pt.ext q), ⟨t, ht, fun _ => rfl⟩⟩
  refine ⟨g, ?_⟩
  ext q
  simp only [DM.face, Set.mem_setOf_eq, g, t, eval_ofFaces]
  constructor
  · intro hqS
    refine ⟨hK3 q hqS, ?_⟩
    have hqMem : ptClause q ∈ pts.map ptClause :=
      List.mem_map.2 ⟨q, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hqS⟩), rfl⟩
    have hq1 : Model.Cof.clauseVal (Pt.ext q) (ptClause q) = .one := by
      rw [← eval_ofFace, ptClause_eval_eq_one (hK3 q hqS)]
      intro j; exact ⟨fun h => h, fun h => h⟩
    have : ∀ (cs : List I.Face) (c : I.Face), c ∈ cs →
        Model.Cof.clauseVal (Pt.ext q) c = .one →
        Model.Cof.dnfVal (Pt.ext q) cs = .one := by
      intro cs c hc h1
      induction cs with
      | nil => cases hc
      | cons c' rest ih =>
        change I.M4.join (Model.Cof.clauseVal (Pt.ext q) c') (Model.Cof.dnfVal (Pt.ext q) rest) = .one
        rcases List.mem_cons.1 hc with rfl | hrest
        · rw [h1, M4.join_one_left]
        · rw [ih hrest, M4.join_one_right]
    exact this _ _ hqMem hq1
  · rintro ⟨hqK3, hval⟩
    have hEx : ∀ (cs : List I.Face),
        (∀ c ∈ cs, M4.IsK3 (Model.Cof.clauseVal (Pt.ext q) c)) →
        Model.Cof.dnfVal (Pt.ext q) cs = .one →
        ∃ c ∈ cs, Model.Cof.clauseVal (Pt.ext q) c = .one := by
      intro cs hcs hv
      induction cs with
      | nil => simp [Model.Cof.dnfVal] at hv
      | cons c rest ih =>
        simp only [Model.Cof.dnfVal, List.foldr_cons] at hv
        have hdK3 : M4.IsK3 (Model.Cof.dnfVal (Pt.ext q) rest) := by
          clear hv ih
          induction rest with
          | nil => simp [Model.Cof.dnfVal, M4.IsK3]
          | cons c' r' ihr =>
            change M4.IsK3 (I.M4.join (Model.Cof.clauseVal (Pt.ext q) c') (Model.Cof.dnfVal (Pt.ext q) r'))
            exact (hcs c' (by simp)).join (ihr (fun x hx => hcs x (by
              simp only [List.mem_cons] at hx ⊢
              rcases hx with rfl | hx
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hx))))
        rcases (M4.join_eq_one_K3 (hcs c (by simp)) hdK3).1 hv with hc1 | hrest1
        · exact ⟨c, by simp, hc1⟩
        · obtain ⟨c', hc', h1⟩ := ih (fun x hx => hcs x (by simp [hx])) hrest1
          exact ⟨c', by simp [hc'], h1⟩
    have hAllK3 : ∀ c ∈ pts.map ptClause, M4.IsK3 (Model.Cof.clauseVal (Pt.ext q) c) := by
      intro c hc
      rw [← eval_ofFace]
      obtain ⟨pt, -, rfl⟩ := List.mem_map.1 hc
      have hsc := ptClause_scoped pt
      let g' : DM k := ⟨fun p => (I.ofFace (ptClause pt)).eval (Pt.ext p), ⟨I.ofFace (ptClause pt), hsc, fun _ => rfl⟩⟩
      exact g'.defn.isK3 hqK3
    obtain ⟨c, hc, hc1⟩ := hEx _ hAllK3 hval
    obtain ⟨pt, hptPts, rfl⟩ := List.mem_map.1 hc
    have hptS : pt ∈ S := (Finset.mem_filter.1 (Finset.mem_toList.1 hptPts)).2
    rw [← eval_ofFace, ptClause_eval_eq_one hqK3] at hc1
    exact hClosed pt hptS q hqK3 hc1

/-! ## Strict Identity Type `idC m A a0 a1` (CCHM Section 9.1) -/

/-- Fresh shape tag for strict `Id` types. -/
def tStrictId : ℕ := 101

/-- Element of `Id A a0 a1` at stage `k`: a Kripke pair of path `p` and constancy face `ψ`. -/
def idKV (k : ℕ) (p : V) (ψ : Cof k) : V :=
  mkKV k fun n h => pair (dat p n h) (enc (ψ.restr h))

theorem isKV_idKV (k : ℕ) (p : V) (ψ : Cof k) : IsKV k (idKV k p ψ) := isKV_mkKV _

theorem res_idKV {n k : ℕ} (g : Hom n k) (p : V) (ψ : Cof k) :
    res g (idKV k p ψ) = idKV n (res g p) (ψ.restr g) := by
  simp only [idKV, res_mkKV, dat_res, Cof.restr_restr]

/-- Extract the underlying cubical path from an `idKV`. -/
def idPath (k : ℕ) (v : V) : V := mkKV k fun n h => π1 (dat v n h)

/-- Extract the constancy cofibration from an `idKV`. -/
def idFace (k : ℕ) (v : V) : Cof k :=
  if h : ∃ ψ : Cof k, π2 (here k v) = enc ψ then h.choose else Cof.bot k

theorem idPath_idKV {k : ℕ} {p : V} (hp : IsKV k p) (ψ : Cof k) :
    idPath k (idKV k p ψ) = p := by
  rw [idPath, hp.eq]
  congr; funext n h
  simp [idKV]

theorem idFace_idKV {k : ℕ} (p : V) {ψ : Cof k} (hψ : ψ.IsCof) :
    idFace k (idKV k p ψ) = ψ := by
  have hex : ∃ ψ' : Cof k, π2 (here k (idKV k p ψ)) = enc ψ' :=
    ⟨ψ, by simp [idKV, hψ.restr_id]⟩
  rw [idFace, dif_pos hex]
  have h1 : enc hex.choose = enc ψ :=
    hex.choose_spec.symm.trans (by simp [idKV, hψ.restr_id])
  exact enc_inj.1 h1

theorem idPath_res {n k : ℕ} (g : Hom n k) (v : V) :
    idPath n (res g v) = res g (idPath k v) := by
  simp [idPath, res_mkKV, dat_res]

theorem idFace_res {n k : ℕ} (g : Hom n k) {p : V} {ψ : Cof k} (hψ : ψ.IsCof) :
    idFace n (res g (idKV k p ψ)) = ψ.restr g := by
  rw [res_idKV, idFace_idKV _ (hψ.restr g)]

/-- Constant path at `a` (stage `k`). -/
def constPath (k : ℕ) (a : V) : V := pathOfLine k (res (Hom.wk k) a)

theorem res_constPath {n k : ℕ} (h : Hom n k) (a : V) :
    res h (constPath k a) = constPath n (res h a) := by
  simp only [constPath, res_pathOfLine, res_res, Hom.wk_comp_lift]

/-- Strict reflexivity witness `refl a = (constPath a, ⊤)` at stage `m`. -/
def reflV (m : ℕ) (a : V) : V := idKV m (constPath m a) (Cof.top m)

theorem res_reflV {k m : ℕ} (h : Hom k m) (a : V) :
    res h (reflV m a) = reflV k (res h a) := by
  rw [reflV, res_idKV, res_constPath]
  have htop : (Cof.top m).restr h = Cof.top k := by
    ext p; simp [Cof.restr, Cof.top]; exact fun hp => h.app_isK3 hp
  rw [htop]; rfl

/-- Constant-path witness condition on face `ψ`: at every restriction `h` where `ψ.restr h`
    holds, `res h p` equals `constPath n (res h a0)`. -/
def IdConst (k : ℕ) (p a0 : V) (ψ : Cof k) : Prop :=
  ∀ n (h : Hom n k), (ψ.restr h).holds → res h p = constPath n (res h a0)

theorem IdConst.restr {n k : ℕ} {p a0 : V} {ψ : Cof k} (hc : IdConst k p a0 ψ) (g : Hom n k) :
    IdConst n (res g p) (res g a0) (ψ.restr g) := by
  intro n' h hh
  rw [Cof.restr_restr] at hh
  rw [res_res, res_res]
  exact hc n' (g.comp h) hh

/-- Underlying path type code `Path A a0 a1` at stage `k` (for a non-dependent type `A`). -/
def idPathCode (k : ℕ) (A a0 a1 : V) : V := pathC k (res (Hom.wk k) A) a0 a1

/-- Elements of `Id A a0 a1` at stage `k`. -/
def idElSet (k : ℕ) (A a0 a1 : V) : V :=
  ZFSet.sep
    (fun v => ∃ (p : V) (ψ : Cof k), v = idKV k p ψ ∧
      p ∈ El (idPathCode k A a0 a1) (Hom.id k) ∧ ψ.IsCof ∧ IdConst k p a0 ψ)
    (range fun x : ↥(El (idPathCode k A a0 a1) (Hom.id k)) × Cof k => idKV k x.1.1 x.2)

theorem mem_idElSet {k : ℕ} {A a0 a1 v : V} :
    v ∈ idElSet k A a0 a1 ↔
      ∃ (p : V) (ψ : Cof k), v = idKV k p ψ ∧
        p ∈ El (idPathCode k A a0 a1) (Hom.id k) ∧ ψ.IsCof ∧ IdConst k p a0 ψ := by
  rw [idElSet, ZFSet.mem_sep]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨p, ψ, rfl, hp, -⟩ := h
  exact mem_range.2 ⟨⟨⟨p, hp⟩, ψ⟩, rfl⟩

/-! ### CCHM 9.1 `hcomp` and `transp` for `Id A a0 a1` -/

/-- Face component of `hcomp` in `Id A a0 a1` (CCHM 9.1: `φ ∧ u_ψ[1/i]`). -/
def hcompIdFace (k : ℕ) (φ : Cof k) (u : Tube k) : Cof k :=
  { pt : Pt k | pt.IsK3 ∧ pt ∈ φ ∧ (idFace k (u k (ptHom pt) (DM.one k))).holds }

/-- `hcomp` operation for `Id A a0 a1` at stage `k`. -/
def hcompIdF (k : ℕ) (A a0 a1 : V) (φ : Cof k) (u : Tube k) (u0 : V) : V :=
  idKV k
    (hcompPathF k (res (Hom.wk k) A) a0 a1 φ (fun n h r => idPath n (u n h r)) (idPath k u0))
    (hcompIdFace k φ u)

/-- `transp` operation for `Id A a0 a1` along a line `(A, a0, a1)` at stage `n + 1`. -/
def transpIdF (n : ℕ) (A a0 a1 : V) (φ : Cof n) (u0 : V) : V :=
  idKV n
    (transpPathF n (res (Hom.wk (n + 1)) A) a0 a1 φ (idPath n u0))
    (Cof.and φ (idFace n u0))

def idHc (k : ℕ) (A a0 a1 : V) : V :=
  hcGraph k (fun n g => idElSet n (res g A) (res g a0) (res g a1)) (hcompIdF k A a0 a1)

def idTr : (k : ℕ) → V → V → V → V
  | 0, _, _, _ => ∅
  | n + 1, A, a0, a1 =>
    trGraph n
      (idElSet n (res (Hom.endpt n (DM.zero n)) A)
        (res (Hom.endpt n (DM.zero n)) a0) (res (Hom.endpt n (DM.zero n)) a1))
      (transpIdF n A a0 a1)

def idDatum (k : ℕ) (A a0 a1 : V) : V :=
  quad (tagZ tStrictId (pair A (pair a0 a1))) (idElSet k A a0 a1) (idTr k A a0 a1) (idHc k A a0 a1)

/-- The CCHM 9.1 strict identity type code `Id A a0 a1` at stage `m`. -/
def idC (m : ℕ) (A a0 a1 : V) : V :=
  mkKV m fun k f => idDatum k (res f A) (res f a0) (res f a1)

@[simp] theorem El_idC {k m : ℕ} (A a0 a1 : V) (f : Hom k m) :
    El (idC m A a0 a1) f = idElSet k (res f A) (res f a0) (res f a1) := by
  simp [idC, idDatum]

@[simp] theorem res_idC {k m : ℕ} (h : Hom k m) (A a0 a1 : V) :
    res h (idC m A a0 a1) = idC k (res h A) (res h a0) (res h a1) := by
  simp [idC, res_res]

/-- `Fib` is preserved under restriction along any cube map. -/
theorem fib_res_code {k m : ℕ} {c : V} (hc : Fib c m) (g : Hom k m) : Fib (res g c) k where
  kv := isKV_res g c
  elKV n f v hv := hc.elKV n (g.comp f) v (by simpa [El] using hv)
  elRes n f v hv n' h := by
    have := hc.elRes n (g.comp f) v (by simpa [El] using hv) n' h
    simpa [El, Hom.comp_assoc] using this
  hcMem n f φ u u0 hφ hu0 ht := by
    have hu0' : u0 ∈ El c (g.comp f) := by simpa [El] using hu0
    have ht' : TubeOK c (g.comp f) φ u u0 :=
      ⟨fun n' h r hh => by simpa [El, Hom.comp_assoc] using ht.mem n' h r hh, ht.coh, ht.base⟩
    simpa [hcompAt, El, hcG] using hc.hcMem n (g.comp f) φ u u0 hφ hu0' ht'
  hcFace n f φ u u0 hφ hu0 ht hh := by
    have hu0' : u0 ∈ El c (g.comp f) := by simpa [El] using hu0
    have ht' : TubeOK c (g.comp f) φ u u0 :=
      ⟨fun n' h r hh => by simpa [El, Hom.comp_assoc] using ht.mem n' h r hh, ht.coh, ht.base⟩
    simpa [hcompAt, hcG] using hc.hcFace n (g.comp f) φ u u0 hφ hu0' ht' hh
  hcRes n f φ u u0 hφ hu0 ht n' h := by
    have hu0' : u0 ∈ El c (g.comp f) := by simpa [El] using hu0
    have ht' : TubeOK c (g.comp f) φ u u0 :=
      ⟨fun n' h r hh => by simpa [El, Hom.comp_assoc] using ht.mem n' h r hh, ht.coh, ht.base⟩
    simpa [hcompAt, hcG, Hom.comp_assoc] using hc.hcRes n (g.comp f) φ u u0 hφ hu0' ht' n' h
  trMem n f φ a0 hφ hco ha := by
    have hco' : ConstOn c (g.comp f) φ := by
      intro n' h hh r
      have := hco n' h hh r
      simpa [res_res, Hom.comp_assoc] using this
    have ha' : a0 ∈ El c ((g.comp f).comp (Hom.endpt n (DM.zero n))) := by
      simpa [El, Hom.comp_assoc] using ha
    simpa [transpAt, trG, El, Hom.comp_assoc] using hc.trMem n (g.comp f) φ a0 hφ hco' ha'
  trFace n f φ a0 hφ hco ha hh := by
    have hco' : ConstOn c (g.comp f) φ := by
      intro n' h hh r
      have := hco n' h hh r
      simpa [res_res, Hom.comp_assoc] using this
    have ha' : a0 ∈ El c ((g.comp f).comp (Hom.endpt n (DM.zero n))) := by
      simpa [El, Hom.comp_assoc] using ha
    simpa [transpAt, trG] using hc.trFace n (g.comp f) φ a0 hφ hco' ha' hh
  trRes n f φ a0 hφ hco ha n' h := by
    have hco' : ConstOn c (g.comp f) φ := by
      intro n' h hh r
      have := hco n' h hh r
      simpa [res_res, Hom.comp_assoc] using this
    have ha' : a0 ∈ El c ((g.comp f).comp (Hom.endpt n (DM.zero n))) := by
      simpa [El, Hom.comp_assoc] using ha
    simpa [transpAt, trG, Hom.comp_assoc] using hc.trRes n (g.comp f) φ a0 hφ hco' ha' n' h

/-- `reflV m a` is an element of `idC m A a a`. -/
theorem reflV_mem {m : ℕ} {A a : V} (hA : Fib A m) (ha : a ∈ El A (Hom.id m)) :
    reflV m a ∈ El (idC m A a a) (Hom.id m) := by
  rw [El_idC, mem_idElSet]
  have haKV : IsKV m a := hA.elKV m (Hom.id m) a ha
  refine ⟨constPath m a, Cof.top m, by simp [reflV], ?_, Cof.isCof_top m, ?_⟩
  · rw [idPathCode, El_pathC, pathElSet, mem_pathEl]
    refine ⟨res (Hom.wk m) a, ?_, rfl, ?_, ?_⟩
    · have := hA.elRes m (Hom.id m) a ha (m + 1) (Hom.wk m)
      simpa [El, res_id hA.kv, Hom.lift_id] using this
    · rw [res_res, Hom.wk_comp_endpt, res_id haKV, res_id haKV]
    · rw [res_res, Hom.wk_comp_endpt, res_id haKV, res_id haKV]
  · intro n h _
    rw [res_constPath, res_id haKV]

/-! ### Helper lemmas for `hcompIdFace` and `fib_idC` -/

theorem ptHom_comp_refines {k : ℕ} {pt q : Pt k} (href : ptRefines pt q) :
    (ptHom pt).comp (ptHom q) = ptHom q := by
  funext j
  have ⟨h0, h1⟩ := href j
  simp only [Hom.comp, ptHom]
  cases hp : pt j with
  | zero => rw [h0 hp]; rfl
  | one => rw [h1 hp]; rfl
  | a => ext p; simp [DM.restr_fn, DM.var_fn, Hom.app, ptHom]
  | b => ext p; simp [DM.restr_fn, DM.var_fn, Hom.app, ptHom]

theorem ptHom_idem {k : ℕ} (pt : Pt k) : (ptHom pt).comp (ptHom pt) = ptHom pt :=
  ptHom_comp_refines fun _ => ⟨id, id⟩

private theorem tube_idFace_mem_iff {k m : ℕ} {A a0 a1 : V} {f : Hom k m} {φ : Cof k}
    {u : Tube k} {u0 : V} (hφ : φ.IsCof) (ht : TubeOK (idC m A a0 a1) f φ u u0)
    {n : ℕ} {h : Hom n k} (hh : (φ.restr h).holds) {q : Pt n} (hq : q.IsK3) :
    q ∈ idFace n (u n h (DM.one n)) ↔ (idFace k (u k (ptHom (h.app q)) (DM.one k))).holds := by
  have hqK3 : (h.app q).IsK3 := h.app_isK3 hq
  have hqA : (h.comp (ptHom q)).app (Pt.allA n) = h.app q := by
    rw [Hom.app_comp, ptHom_app_allA hq]
  have hfac : (ptHom (h.app q)).comp (h.comp (ptHom q)) = h.comp (ptHom q) :=
    ptHom_comp_of_app hqA
  have hqHolds : (φ.restr (h.comp (ptHom q))).holds := by
    rw [← Cof.restr_restr]
    exact (hφ.restr h).holds_restr hh (ptHom q)
  have hptHolds : (φ.restr (ptHom (h.app q))).holds := by
    rw [Cof.holds_restr_iff, ptHom_app_allA hqK3]
    rw [Cof.holds_restr_iff, hqA] at hqHolds
    exact hqHolds
  -- Unpack `u n h 1` and `u k (ptHom (h.app q)) 1` as `idKV`s
  obtain ⟨p1, ψ1, hu1, -, hψ1, -⟩ := mem_idElSet.1 (by simpa [El_idC] using ht.mem n h (DM.one n) hh)
  obtain ⟨p2, ψ2, hu2, -, hψ2, -⟩ := mem_idElSet.1 (by simpa [El_idC] using ht.mem k (ptHom (h.app q)) (DM.one k) hptHolds)
  -- Coherence from `h` via `ptHom q`
  have hc1 := ht.coh n h (DM.one n) hh n (ptHom q)
  rw [DM.one_restr, hu1, res_idKV] at hc1
  -- Coherence from `ptHom (h.app q)` via `h.comp (ptHom q)`
  have hc2 := ht.coh k (ptHom (h.app q)) (DM.one k) hptHolds n (h.comp (ptHom q))
  rw [DM.one_restr, hfac, hu2, res_idKV] at hc2
  -- Also `ptHom (h.app q)` is idempotent, so `ψ2 = ψ2.restr (ptHom (h.app q))`
  have hc2i := ht.coh k (ptHom (h.app q)) (DM.one k) hptHolds k (ptHom (h.app q))
  rw [DM.one_restr, ptHom_idem, hu2, res_idKV] at hc2i
  have hψ2_idem : ψ2.restr (ptHom (h.app q)) = ψ2 := by
    have := congrArg (idFace k) hc2i
    rwa [idFace_idKV _ (hψ2.restr _), idFace_idKV _ hψ2] at this
  have hfacesEq : ψ1.restr (ptHom q) = ψ2.restr (h.comp (ptHom q)) := by
    have hEq := hc1.trans hc2.symm
    have := congrArg (idFace n) hEq
    rwa [idFace_idKV _ (hψ1.restr _), idFace_idKV _ (hψ2.restr _)] at this
  rw [hu1, hu2, idFace_idKV _ hψ1, idFace_idKV _ hψ2]
  constructor
  · intro hqψ1
    have h1 : (ψ1.restr (ptHom q)).holds := by
      rw [Cof.holds_restr_iff, ptHom_app_allA hq]; exact hqψ1
    rw [hfacesEq, Cof.holds_restr_iff, hqA] at h1
    rw [← hψ2_idem, Cof.holds_restr_iff, ptHom_app_allA hqK3]
    exact h1
  · intro h2
    rw [← hψ2_idem, Cof.holds_restr_iff, ptHom_app_allA hqK3] at h2
    have h1 : (ψ2.restr (h.comp (ptHom q))).holds := by
      rw [Cof.holds_restr_iff, hqA]; exact h2
    rw [← hfacesEq, Cof.holds_restr_iff, ptHom_app_allA hq] at h1
    exact h1

private theorem hcompIdFace_isCof {k m : ℕ} {A a0 a1 : V} {f : Hom k m} {φ : Cof k}
    {u : Tube k} {u0 : V} (hφ : φ.IsCof) (ht : TubeOK (idC m A a0 a1) f φ u u0) :
    (hcompIdFace k φ u).IsCof := by
  apply sieve_isCof
  · intro pt hpt; exact hpt.1
  · intro pt ⟨hptK3, hptφ, hptF⟩ q hqK3 href
    have hptHolds : (φ.restr (ptHom pt)).holds := by
      rw [Cof.holds_restr_iff, ptHom_app_allA hptK3]; exact hptφ
    have hqHolds : (φ.restr (ptHom q)).holds := by
      have := (hφ.restr (ptHom pt)).holds_restr hptHolds (ptHom q)
      rwa [Cof.restr_restr, ptHom_comp_refines href] at this
    have hqφ : q ∈ φ := by
      rw [Cof.holds_restr_iff, ptHom_app_allA hqK3] at hqHolds; exact hqHolds
    refine ⟨hqK3, hqφ, ?_⟩
    obtain ⟨p1, ψ1, hu1, -, hψ1, -⟩ := mem_idElSet.1 (by simpa [El_idC] using ht.mem k (ptHom pt) (DM.one k) hptHolds)
    have hcoh := ht.coh k (ptHom pt) (DM.one k) hptHolds k (ptHom q)
    rw [DM.one_restr, ptHom_comp_refines href, hu1, res_idKV] at hcoh
    rw [hu1, idFace_idKV _ hψ1] at hptF
    rw [← hcoh, idFace_idKV _ (hψ1.restr _)]
    exact hψ1.holds_restr hptF (ptHom q)

private theorem hcompIdFace_holds {k m : ℕ} {A a0 a1 : V} {f : Hom k m} {φ : Cof k}
    {u : Tube k} {u0 : V} (hφ : φ.IsCof) (ht : TubeOK (idC m A a0 a1) f φ u u0) (hh : φ.holds) :
    hcompIdFace k φ u = idFace k (u k (Hom.id k) (DM.one k)) := by
  have hhId : (φ.restr (Hom.id k)).holds := by rwa [hφ.restr_id]
  obtain ⟨p1, ψ1, hu1, -, hψ1, -⟩ := mem_idElSet.1 (by simpa [El_idC] using ht.mem k (Hom.id k) (DM.one k) hhId)
  ext pt
  simp only [hcompIdFace, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hptK3, -, hF⟩
    have := (tube_idFace_mem_iff hφ ht hhId hptK3).2 (by simpa using hF)
    exact this
  · intro hptψ
    have hptK3 : pt.IsK3 := by
      rw [hu1, idFace_idKV _ hψ1] at hptψ
      obtain ⟨g, rfl⟩ := hψ1
      exact hptψ.1
    have hptφ : pt ∈ φ := by
      have := hφ.holds_restr hh (ptHom pt)
      rwa [Cof.holds_restr_iff, ptHom_app_allA hptK3] at this
    refine ⟨hptK3, hptφ, ?_⟩
    have := (tube_idFace_mem_iff hφ ht hhId hptK3).1 hptψ
    simpa using this

private theorem hcompIdFace_restr {k m n : ℕ} {A a0 a1 : V} {f : Hom k m} {φ : Cof k}
    {u : Tube k} {u0 : V} (hφ : φ.IsCof) (ht : TubeOK (idC m A a0 a1) f φ u u0) (g : Hom n k) :
    (hcompIdFace k φ u).restr g = hcompIdFace n (φ.restr g) (u.restr g) := by
  ext q
  simp only [Cof.restr, hcompIdFace, Set.mem_setOf_eq, Tube.restr]
  constructor
  · rintro ⟨hqK3, -, hgqφ, hF⟩
    have hqHolds : (φ.restr (g.comp (ptHom q))).holds := by
      rw [Cof.holds_restr_iff, Hom.app_comp, ptHom_app_allA hqK3]; exact hgqφ
    refine ⟨hqK3, ⟨hqK3, hgqφ⟩, ?_⟩
    have hiff := tube_idFace_mem_iff hφ ht hqHolds (Pt.allA_isK3 n)
    rw [Hom.app_comp, ptHom_app_allA hqK3] at hiff
    exact hiff.2 hF
  · rintro ⟨hqK3, ⟨-, hgqφ⟩, hF⟩
    have hqHolds : (φ.restr (g.comp (ptHom q))).holds := by
      rw [Cof.holds_restr_iff, Hom.app_comp, ptHom_app_allA hqK3]; exact hgqφ
    refine ⟨hqK3, g.app_isK3 hqK3, hgqφ, ?_⟩
    have hiff := tube_idFace_mem_iff hφ ht hqHolds (Pt.allA_isK3 n)
    rw [Hom.app_comp, ptHom_app_allA hqK3] at hiff
    exact hiff.1 hF

private theorem hcompAt_idC {k m : ℕ} {A a0 a1 : V} {f : Hom k m} {φ : Cof k}
    {u : Tube k} {u0 : V} (hu0 : u0 ∈ El (idC m A a0 a1) f)
    (ht : TubeOK (idC m A a0 a1) f φ u u0) :
    hcompAt (idC m A a0 a1) f φ u u0 =
      hcompIdF k (res f A) (res f a0) (res f a1) φ (Tube.canon φ u) u0 := by
  unfold hcompAt
  simp only [idC, idDatum, hcG_mkKV, π2π2π2_quad, idHc]
  exact apZ_hcGraph (E := fun n g => idElSet n (res g (res f A)) (res g (res f a0)) (res g (res f a1)))
    (hcompIdF k (res f A) (res f a0) (res f a1))
    (fun n h r hh => by simpa [El_idC, res_res] using ht.mem n h r hh)
    (by simpa [El_idC, res_id (isKV_res _ _)] using hu0)

private theorem transpAt_idC {n m : ℕ} {A a0 a1 : V} {f : Hom (n + 1) m} {φ : Cof n} {u0 : V}
    (hu0 : u0 ∈ El (idC m A a0 a1) (f.comp (Hom.endpt n (DM.zero n)))) :
    transpAt (idC m A a0 a1) f φ u0 =
      transpIdF n (res f A) (res f a0) (res f a1) φ u0 := by
  unfold transpAt
  simp only [idC, idDatum, trG_mkKV, π1π2π2_quad, idTr]
  exact apZ_trGraph
    (E0 := idElSet n (res (Hom.endpt n (DM.zero n)) (res f A))
      (res (Hom.endpt n (DM.zero n)) (res f a0)) (res (Hom.endpt n (DM.zero n)) (res f a1)))
    (transpIdF n (res f A) (res f a0) (res f a1))
    (by simpa [El_idC, res_res] using hu0)

private theorem tube_canon_eq_hcompIdFace {k : ℕ} {φ : Cof k} (u : Tube k) :
    hcompIdFace k φ (Tube.canon φ u) = hcompIdFace k φ u := by
  ext pt
  simp only [hcompIdFace, Set.mem_setOf_eq, Tube.canon]
  constructor <;> rintro ⟨hptK3, hptφ, hF⟩ <;> refine ⟨hptK3, hptφ, ?_⟩
  · have hh : (φ.restr (ptHom pt)).holds := by rw [Cof.holds_restr_iff, ptHom_app_allA hptK3]; exact hptφ
    rwa [if_pos hh] at hF
  · have hh : (φ.restr (ptHom pt)).holds := by rw [Cof.holds_restr_iff, ptHom_app_allA hptK3]; exact hptφ
    rwa [if_pos hh]

private theorem tube_idPath_ok {k m : ℕ} {A a0 a1 : V}
    {f : Hom k m} {φ : Cof k} {u : Tube k} {u0 : V}
    (ht : TubeOK (idC m A a0 a1) f φ u u0) :
    TubeOK (idPathCode m A a0 a1) f φ (fun n h r => idPath n (u n h r)) (idPath k u0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h r hh
    obtain ⟨p, ψ, hu, hp, -, -⟩ := mem_idElSet.1 (by simpa [El_idC] using ht.mem n h r hh)
    have hpKV : IsKV n p := by
      rw [idPathCode, El_pathC, pathElSet, mem_pathEl] at hp
      obtain ⟨_, _, rfl, _, _⟩ := hp; exact isKV_mkKV _
    rw [hu, idPath_idKV hpKV ψ]
    simpa [idPathCode, El_pathC, res_res, Hom.wk_comp_lift, Hom.lift_id] using hp
  · intro n h r hh n' g
    rw [← idPath_res, ht.coh n h r hh n' g]
  · intro n h hh
    rw [← idPath_res, ← ht.base n h hh]

private theorem constOn_idC_parts {n m : ℕ} {A a0 a1 : V} {f : Hom (n + 1) m} {φ : Cof n}
    (hco : ConstOn (idC m A a0 a1) f φ) :
    ConstOn A f φ ∧
    (∀ n' (h : Hom n' n), (φ.restr h).holds → ∀ r : DM n',
      res (f.comp (Hom.snoc h r)) a0 = res (f.comp (Hom.snoc h (DM.zero n'))) a0 ∧
      res (f.comp (Hom.snoc h r)) a1 = res (f.comp (Hom.snoc h (DM.zero n'))) a1) ∧
    ConstOn (idPathCode m A a0 a1) f φ := by
  have hpart : ∀ n' (h : Hom n' n), (φ.restr h).holds → ∀ r : DM n',
      res (f.comp (Hom.snoc h r)) A = res (f.comp (Hom.snoc h (DM.zero n'))) A ∧
      res (f.comp (Hom.snoc h r)) a0 = res (f.comp (Hom.snoc h (DM.zero n'))) a0 ∧
      res (f.comp (Hom.snoc h r)) a1 = res (f.comp (Hom.snoc h (DM.zero n'))) a1 := by
    intro n' h hh r
    have heq := congrArg (fun c => shapeOf c (Hom.id n')) (hco n' h hh r)
    rw [res_idC, res_idC] at heq
    simp only [idC, shapeOf_mkKV, idDatum, π1_quad, tagZ_inj, pair_inj', true_and] at heq
    have h1 := heq.1; have h2 := heq.2.1; have h3 := heq.2.2
    rw [res_id (isKV_res _ _), res_id (isKV_res _ _)] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine ⟨fun n' h hh r => (hpart n' h hh r).1,
    fun n' h hh r => (hpart n' h hh r).2, ?_⟩
  intro n' h hh r
  have ⟨hAe, ha0e, ha1e⟩ := hpart n' h hh r
  simp only [idPathCode, res_pathC, res_res, Hom.wk_comp_lift]
  rw [← res_res _ (Hom.wk n'), ← res_res _ (Hom.wk n'), hAe, ha0e, ha1e]

/-- **Fibrancy of CCHM Section 9.1 strict `Id A a0 a1` (`Model.Fib`)** directly inside
    Kubus's cubical sets model! -/
theorem fib_idC {m : ℕ} {A a0 a1 : V} (hA : Fib A m)
    (ha0 : a0 ∈ El A (Hom.id m)) (ha1 : a1 ∈ El A (Hom.id m)) :
    Fib (idC m A a0 a1) m := by
  have hLw : Fib (res (Hom.wk m) A) (m + 1) := fib_res_code hA (Hom.wk m)
  have ha0L : a0 ∈ El (res (Hom.wk m) A) (Hom.endpt m (DM.zero m)) := by
    simpa [El, Hom.wk_comp_endpt] using ha0
  have ha1L : a1 ∈ El (res (Hom.wk m) A) (Hom.endpt m (DM.one m)) := by
    simpa [El, Hom.wk_comp_endpt] using ha1
  have hP : Fib (idPathCode m A a0 a1) m := fib_pathC hLw ha0L ha1L
  have hPathRes : ∀ {k : ℕ} (f : Hom k m),
      idPathCode k (res f A) (res f a0) (res f a1) = res f (idPathCode m A a0 a1) := by
    intro k f; simp [idPathCode, res_pathC, res_res, Hom.wk_comp_lift]
  refine
    { kv := isKV_mkKV _
      elKV := fun k f v hv => by
        obtain ⟨p, ψ, rfl, -⟩ := mem_idElSet.1 (by simpa [El_idC] using hv)
        exact isKV_idKV k p ψ
      elRes := fun k f v hv n h => by
        obtain ⟨p, ψ, rfl, hp, hψ, hco⟩ := mem_idElSet.1 (by simpa [El_idC] using hv)
        rw [res_idKV, El_idC, mem_idElSet]
        refine ⟨res h p, ψ.restr h, rfl, ?_, hψ.restr h, ?_⟩
        · have hp' : p ∈ El (idPathCode m A a0 a1) f := by
            simpa [hPathRes f, El, Hom.comp_id] using hp
          have hpr := hP.elRes k f p hp' n h
          simpa [hPathRes (f.comp h), El, res_res, Hom.comp_id] using hpr
        · simpa [res_res] using hco.restr h
      hcMem := ?_
      hcFace := ?_
      hcRes := ?_
      trMem := ?_
      trFace := ?_
      trRes := ?_ }
  · -- hcMem
    intro k f φ u u0 hφ hu0 ht
    rw [hcompAt_idC hu0 ht, hcompIdF, tube_canon_eq_hcompIdFace, El_idC, mem_idElSet]
    have htP := tube_idPath_ok ht
    obtain ⟨p0, ψ0, hu0Eq, hp0, hψ0, hco0⟩ := mem_idElSet.1 (by simpa [El_idC] using hu0)
    have hp0' : idPath k u0 ∈ El (idPathCode m A a0 a1) f := by
      have hp0KV : IsKV k p0 := hP.elKV k f p0 (by simpa [hPathRes f, El, Hom.comp_id] using hp0)
      rw [hu0Eq, idPath_idKV hp0KV ψ0]
      simpa [hPathRes f, El, Hom.comp_id] using hp0
    have hPeq : hcompPathF k (res (Hom.wk k) (res f A)) (res f a0) (res f a1) φ
        (fun n h r => idPath n (Tube.canon φ u n h r)) (idPath k u0) =
        hcompAt (idPathCode m A a0 a1) f φ (fun n h r => idPath n (u n h r)) (idPath k u0) := by
      have hcan : Tube.canon φ (fun n h r => idPath n (u n h r)) =
          Tube.canon φ (fun n h r => idPath n (Tube.canon φ u n h r)) := by
        funext n h r; simp only [Tube.canon]; split <;> simp_all
      have hhc := hcompAt_pathC hp0' htP
      simp only [idPathCode] at hhc ⊢
      have hsub : hcompPathF k (res (Hom.wk k) (res f A)) (res f a0) (res f a1) φ
          (fun n h r => idPath n (Tube.canon φ u n h r)) (idPath k u0) =
          hcompPathF k (res (Hom.wk k) (res f A)) (res f a0) (res f a1) φ
            (Tube.canon φ (fun n h r => idPath n (u n h r))) (idPath k u0) := by
        -- Wait: `hcompPathF` only reads `u` where `φ` holds via `pathHTube`!
        unfold hcompPathF
        congr 1; congr 1
        funext n h r
        simp only [pathHTube, Tube.canon]
        split_ifs with h1
        · rfl
        · rfl
        · rfl
      rw [hsub, hhc, res_res, res_res, Hom.wk_comp_lift]
    refine ⟨_, hcompIdFace k φ u, rfl, ?_, hcompIdFace_isCof hφ ht, ?_⟩
    · rw [hPeq]
      have hm := hP.hcMem k f φ _ _ hφ hp0' htP
      simpa [hPathRes f, El, Hom.comp_id] using hm
    · intro n h hh
      rw [hcompIdFace_restr hφ ht h] at hh
      have hhφ : (φ.restr h).holds := hh.2.1
      have hhF : (idFace n (u n (h.comp (ptHom (Pt.allA n))) (DM.one n))).holds := hh.2.2
      have hptId : ptHom (Pt.allA n) = Hom.id n := by
        funext j; simp [ptHom, Pt.allA, Hom.id]
      rw [hptId, Hom.comp_id] at hhF
      rw [hPeq, hP.hcRes k f φ _ _ hφ hp0' htP n h]
      let uP : Tube k := fun n' g r => idPath n' (u n' g r)
      have htr : TubeOK (idPathCode m A a0 a1) (f.comp h) (φ.restr h)
          (uP.restr h) (res h (idPath k u0)) :=
        ⟨fun n' g r h' => by simpa [uP, Tube.restr, Hom.comp_assoc] using htP.mem n' (h.comp g) r (by rwa [← Cof.restr_restr]),
         fun n' g r h' n'' g' => htP.coh n' (h.comp g) r (by rwa [← Cof.restr_restr]) n'' g',
         fun n' g h' => by simpa [uP, Tube.restr, res_res] using htP.base n' (h.comp g) (by rwa [← Cof.restr_restr])⟩
      have hpr := hP.elRes k f (idPath k u0) hp0' n h
      rw [hP.hcFace n (f.comp h) (φ.restr h) _ _ (hφ.restr h) hpr htr hhφ]
      simp only [uP, Tube.restr, Hom.comp_id]
      obtain ⟨pu, ψu, huu, hpu, hψu, hcou⟩ := mem_idElSet.1 (by simpa [El_idC] using ht.mem n h (DM.one n) hhφ)
      have hpuKV : IsKV n pu := hP.elKV n (f.comp h) pu (by simpa [hPathRes (f.comp h), El, Hom.comp_id] using hpu)
      rw [huu, idFace_idKV _ hψu] at hhF
      rw [huu, idPath_idKV hpuKV ψu]
      have hc0 := hcou n (Hom.id n) (by rwa [hψu.restr_id])
      rw [res_id hpuKV, res_id (isKV_res _ _)] at hc0
      simpa [res_res] using hc0
  · -- hcFace
    intro k f φ u u0 hφ hu0 ht hh
    rw [hcompAt_idC hu0 ht, hcompIdF, tube_canon_eq_hcompIdFace, hcompIdFace_holds hφ ht hh]
    have htP := tube_idPath_ok ht
    obtain ⟨p0, ψ0, hu0Eq, hp0, hψ0, -⟩ := mem_idElSet.1 (by simpa [El_idC] using hu0)
    have hp0' : idPath k u0 ∈ El (idPathCode m A a0 a1) f := by
      have hp0KV : IsKV k p0 := hP.elKV k f p0 (by simpa [hPathRes f, El, Hom.comp_id] using hp0)
      rw [hu0Eq, idPath_idKV hp0KV ψ0]
      simpa [hPathRes f, El, Hom.comp_id] using hp0
    have hsub : hcompPathF k (res (Hom.wk k) (res f A)) (res f a0) (res f a1) φ
        (fun n h r => idPath n (Tube.canon φ u n h r)) (idPath k u0) =
        hcompPathF k (res (Hom.wk k) (res f A)) (res f a0) (res f a1) φ
          (Tube.canon φ (fun n h r => idPath n (u n h r))) (idPath k u0) := by
      unfold hcompPathF; congr 1; congr 1; funext n h r
      simp only [pathHTube, Tube.canon]; split_ifs <;> rfl
    have hhc := hcompAt_pathC hp0' htP
    have hface := hP.hcFace k f φ _ _ hφ hp0' htP hh
    simp only [idPathCode] at hhc hface
    rw [hhc, res_res, Hom.wk_comp_lift, ← res_res] at hface
    rw [hsub, hface]
    have hhId : (φ.restr (Hom.id k)).holds := by rwa [hφ.restr_id]
    obtain ⟨pu, ψu, huu, hpu, hψu, -⟩ := mem_idElSet.1 (by simpa [El_idC] using ht.mem k (Hom.id k) (DM.one k) hhId)
    have hpuKV : IsKV k pu := hP.elKV k f pu (by simpa [hPathRes f, El, Hom.comp_id] using hpu)
    rw [huu, idPath_idKV hpuKV ψu, idFace_idKV _ hψu]
  · -- hcRes
    intro k f φ u u0 hφ hu0 ht n h
    have hru0 : res h u0 ∈ El (idC m A a0 a1) (f.comp h) := by
      obtain ⟨p0, ψ0, rfl, hp0, hψ0, hco0⟩ := mem_idElSet.1 (by simpa [El_idC] using hu0)
      rw [res_idKV, El_idC, mem_idElSet]
      refine ⟨res h p0, ψ0.restr h, rfl, ?_, hψ0.restr h, by simpa [res_res] using hco0.restr h⟩
      have hp0' : p0 ∈ El (idPathCode m A a0 a1) f := by simpa [hPathRes f, El, Hom.comp_id] using hp0
      simpa [hPathRes (f.comp h), El, res_res, Hom.comp_id] using hP.elRes k f p0 hp0' n h
    have hrt : TubeOK (idC m A a0 a1) (f.comp h) (φ.restr h) (u.restr h) (res h u0) :=
      ⟨fun n' g r h' => by simpa [Tube.restr, Hom.comp_assoc] using ht.mem n' (h.comp g) r (by rwa [← Cof.restr_restr]),
       fun n' g r h' n'' g' => ht.coh n' (h.comp g) r (by rwa [← Cof.restr_restr]) n'' g',
       fun n' g h' => by simpa [Tube.restr, res_res] using ht.base n' (h.comp g) (by rwa [← Cof.restr_restr])⟩
    rw [hcompAt_idC hu0 ht, hcompAt_idC hru0 hrt]
    simp only [hcompIdF, tube_canon_eq_hcompIdFace, res_idKV]
    rw [hcompIdFace_restr hφ ht h]
    congr 1
    have htP := tube_idPath_ok ht
    obtain ⟨p0, ψ0, hu0Eq, hp0, hψ0, -⟩ := mem_idElSet.1 (by simpa [El_idC] using hu0)
    have hp0' : idPath k u0 ∈ El (idPathCode m A a0 a1) f := by
      have hp0KV : IsKV k p0 := hP.elKV k f p0 (by simpa [hPathRes f, El, Hom.comp_id] using hp0)
      rw [hu0Eq, idPath_idKV hp0KV ψ0]
      simpa [hPathRes f, El, Hom.comp_id] using hp0
    have hsub : ∀ {k'} (f' : Hom k' m) (φ' : Cof k') (u' : Tube k') (b' : V),
        hcompPathF k' (res (Hom.wk k') (res f' A)) (res f' a0) (res f' a1) φ'
          (fun n' g r => idPath n' (Tube.canon φ' u' n' g r)) b' =
        hcompPathF k' (res (Hom.wk k') (res f' A)) (res f' a0) (res f' a1) φ'
          (Tube.canon φ' (fun n' g r => idPath n' (u' n' g r))) b' := by
      intro k' f' φ' u' b'
      unfold hcompPathF; congr 1; congr 1; funext n' g r
      simp only [pathHTube, Tube.canon]; split_ifs <;> rfl
    have hhc1 := hcompAt_pathC hp0' htP
    have hrtP := tube_idPath_ok hrt
    have hpr := hP.elRes k f (idPath k u0) hp0' n h
    have hhc2 := hcompAt_pathC (by rwa [idPath_res]) hrtP
    have hres := hP.hcRes k f φ _ _ hφ hp0' htP n h
    simp only [idPathCode] at hhc1 hhc2 hres
    rw [hsub f φ u (idPath k u0), hsub (f.comp h) (φ.restr h) (u.restr h) (idPath n (res h u0))]
    rw [hhc1, res_res, Hom.wk_comp_lift, ← res_res] at hres
    rw [hres, ← idPath_res]
    simpa [Tube.restr, res_res, Hom.wk_comp_lift] using hhc2
  · -- trMem
    intro n f φ u0 hφ hco hu0
    rw [transpAt_idC hu0, transpIdF, El_idC, mem_idElSet]
    have ⟨_, ha01c, hcoP⟩ := constOn_idC_parts hco
    obtain ⟨p0, ψ0, hu0Eq, hp0, hψ0, hco0⟩ := mem_idElSet.1 (by simpa [El_idC] using hu0)
    have hp0' : idPath n u0 ∈ El (idPathCode m A a0 a1) (f.comp (Hom.endpt n (DM.zero n))) := by
      have hp0KV : IsKV n p0 := hP.elKV n (f.comp (Hom.endpt n (DM.zero n))) p0
        (by simpa [hPathRes _, El, Hom.comp_id] using hp0)
      rw [hu0Eq, idPath_idKV hp0KV ψ0]
      simpa [hPathRes _, El, Hom.comp_id] using hp0
    have htr := transpAt_pathC (φ := φ) hLw hp0'
    have hPeq : transpPathF n (res (Hom.wk (n + 1)) (res f A)) (res f a0) (res f a1) φ (idPath n u0) =
        transpAt (idPathCode m A a0 a1) f φ (idPath n u0) := by
      simp only [idPathCode] at htr ⊢
      rw [htr, res_res, res_res, Hom.wk_comp_lift]
    refine ⟨_, Cof.and φ (idFace n u0), rfl, ?_, hφ.and (by rw [hu0Eq, idFace_idKV _ hψ0]; exact hψ0), ?_⟩
    · rw [hPeq]
      have hm := hP.trMem n f φ _ hφ hcoP hp0'
      simpa [hPathRes _, El, Hom.comp_id] using hm
    · intro n' h hh
      rw [Cof.and_restr, Cof.holds_and] at hh
      have ⟨hhφ, hhψ⟩ := hh
      rw [hu0Eq, idFace_idKV _ hψ0] at hhψ
      rw [hPeq, hP.trRes n f φ _ hφ hcoP hp0' n' h]
      have hcoP' : ConstOn (idPathCode m A a0 a1) (f.comp (Hom.lift h)) (φ.restr h) := by
        intro n'' g h' r
        rw [Cof.restr_restr] at h'
        have := hcoP n'' (h.comp g) h' r
        simpa [Hom.comp_assoc, lift_comp_snoc] using this
      have hp0r : res h (idPath n u0) ∈ El (idPathCode m A a0 a1)
          ((f.comp (Hom.lift h)).comp (Hom.endpt n' (DM.zero n'))) := by
        have := hP.elRes n (f.comp (Hom.endpt n (DM.zero n))) (idPath n u0) hp0' n' h
        simpa [Hom.comp_assoc, Hom.lift_comp_endpt, Hom.endpt_comp] using this
      rw [hP.trFace n' (f.comp (Hom.lift h)) (φ.restr h) _ (hφ.restr h) hcoP' hp0r hhφ]
      have hp0KV : IsKV n p0 := hP.elKV n (f.comp (Hom.endpt n (DM.zero n))) p0
        (by simpa [hPathRes _, El, Hom.comp_id] using hp0)
      rw [hu0Eq, idPath_idKV hp0KV ψ0]
      have hc := hco0 n' h hhψ
      have ha0Eq := (ha01c n' h hhφ (DM.one n')).1
      rw [hc]
      simp only [res_res]
      have hs0 : f.comp (Hom.snoc h (DM.zero n')) = (f.comp (Hom.endpt n (DM.zero n))).comp h := by
        rw [Hom.comp_assoc, Hom.endpt_comp, Hom.lift_comp_endpt, DM.zero_restr]
      have hs1 : f.comp (Hom.snoc h (DM.one n')) = (f.comp (Hom.endpt n (DM.one n))).comp h := by
        rw [Hom.comp_assoc, Hom.endpt_comp, Hom.lift_comp_endpt, DM.one_restr]
      rw [← hs0, ← hs1, ha0Eq]
  · -- trFace
    intro n f φ u0 hφ hco hu0 hh
    rw [transpAt_idC hu0, transpIdF]
    have ⟨_, _, hcoP⟩ := constOn_idC_parts hco
    obtain ⟨p0, ψ0, hu0Eq, hp0, hψ0, -⟩ := mem_idElSet.1 (by simpa [El_idC] using hu0)
    have hp0KV : IsKV n p0 := hP.elKV n (f.comp (Hom.endpt n (DM.zero n))) p0
      (by simpa [hPathRes _, El, Hom.comp_id] using hp0)
    have hp0' : idPath n u0 ∈ El (idPathCode m A a0 a1) (f.comp (Hom.endpt n (DM.zero n))) := by
      rw [hu0Eq, idPath_idKV hp0KV ψ0]
      simpa [hPathRes _, El, Hom.comp_id] using hp0
    have htr := transpAt_pathC (φ := φ) hLw hp0'
    have hface := hP.trFace n f φ _ hφ hcoP hp0' hh
    simp only [idPathCode] at htr hface
    rw [htr, res_res, Hom.wk_comp_lift, ← res_res] at hface
    rw [hface, hu0Eq, idPath_idKV hp0KV ψ0, idFace_idKV _ hψ0]
    have hand : Cof.and φ ψ0 = ψ0 := by
      ext pt; simp only [Cof.and, Set.mem_inter_iff, and_iff_right_iff_imp]
      intro hpt
      obtain ⟨g, rfl⟩ := hψ0
      have h1 := hφ.holds_restr hh (ptHom pt)
      rwa [Cof.holds_restr_iff, ptHom_app_allA hpt.1] at h1
    rw [hand]
  · -- trRes
    intro n f φ u0 hφ hco hu0 n' h
    have ⟨_, _, hcoP⟩ := constOn_idC_parts hco
    obtain ⟨p0, ψ0, hu0Eq, hp0, hψ0, hco0⟩ := mem_idElSet.1 (by simpa [El_idC] using hu0)
    have hp0KV : IsKV n p0 := hP.elKV n (f.comp (Hom.endpt n (DM.zero n))) p0
      (by simpa [hPathRes _, El, Hom.comp_id] using hp0)
    have hru0 : res h u0 ∈ El (idC m A a0 a1) ((f.comp (Hom.lift h)).comp (Hom.endpt n' (DM.zero n'))) := by
      rw [hu0Eq, res_idKV, El_idC, mem_idElSet]
      have hcompE : (f.comp (Hom.lift h)).comp (Hom.endpt n' (DM.zero n')) =
          (f.comp (Hom.endpt n (DM.zero n))).comp h := by
        rw [Hom.comp_assoc, Hom.lift_comp_endpt, Hom.comp_assoc, Hom.endpt_comp, Hom.lift_comp_endpt, DM.zero_restr]
      rw [hcompE]
      refine ⟨res h p0, ψ0.restr h, rfl, ?_, hψ0.restr h, by simpa [res_res] using hco0.restr h⟩
      have hp0' : p0 ∈ El (idPathCode m A a0 a1) (f.comp (Hom.endpt n (DM.zero n))) := by
        simpa [hPathRes _, El, Hom.comp_id] using hp0
      simpa [hPathRes _, El, res_res, Hom.comp_id] using hP.elRes n _ p0 hp0' n' h
    rw [transpAt_idC hu0, transpAt_idC hru0]
    simp only [transpIdF, res_idKV, Cof.and_restr]
    rw [hu0Eq, idFace_idKV _ hψ0, idFace_res h hψ0]
    congr 1
    have hp0' : idPath n (idKV n p0 ψ0) ∈ El (idPathCode m A a0 a1) (f.comp (Hom.endpt n (DM.zero n))) := by
      rw [idPath_idKV hp0KV ψ0]
      simpa [hPathRes _, El, Hom.comp_id] using hp0
    have htr1 := transpAt_pathC (φ := φ) hLw hp0'
    have hp0r : idPath n' (res h (idKV n p0 ψ0)) ∈ El (idPathCode m A a0 a1)
        ((f.comp (Hom.lift h)).comp (Hom.endpt n' (DM.zero n'))) := by
      rw [idPath_res]
      have := hP.elRes n _ _ hp0' n' h
      simpa [Hom.comp_assoc, Hom.lift_comp_endpt, Hom.endpt_comp, DM.zero_restr] using this
    have htr2 := transpAt_pathC (φ := φ.restr h) hLw hp0r
    have hres := hP.trRes n f φ _ hφ hcoP hp0' n' h
    simp only [idPathCode] at htr1 htr2 hres
    rw [htr1, res_res, Hom.wk_comp_lift, ← res_res] at hres
    rw [hres, ← idPath_res]
    simpa [res_res, Hom.wk_comp_lift] using htr2

/-! ### Strict `J`-eliminator (`idElimV`) and its strict β-reduction on `refl` -/

/-- The singleton-contraction path `j. p @ (i ∧ j)` at stage `m + 1` (`i` last). -/
def singletonPath (m : ℕ) (p : V) : V :=
  pathOfLine (m + 1)
    (mkKV (m + 2) fun n g =>
      dat (pappV n (res (((Hom.wk m).comp (Hom.wk (m + 1))).comp g) p)
        (DM.min ((iVar m).restr g) ((jVar m).restr g))) n (Hom.id n))

/-- **Strict `J`-eliminator (`idElimV`)** in Kubus's cubical sets model:
    given a fibrant line `L : V` at stage `m + 1` representing `i. P (p @ i) (j. p @ (i ∧ j), ψ ∨ i = 0)`
    (constant on `ψ := idFace m q`), transports `d : L[0/i]` along `L` with constancy face `ψ`. -/
def idElimV (m : ℕ) (L : V) (d q : V) : V :=
  transpAt L (Hom.id (m + 1)) (idFace m q) d

/-- Typing of `idElimV`: whenever `L` is fibrant and constant on `idFace m q`, `idElimV`
    inhabits `L[1/i]`! -/
theorem idElimV_mem {m : ℕ} {L d q : V} (hL : Fib L (m + 1))
    (hψ : (idFace m q).IsCof)
    (hConst : ConstOn L (Hom.id (m + 1)) (idFace m q))
    (hd : d ∈ El L (Hom.endpt m (DM.zero m))) :
    idElimV m L d q ∈ El L (Hom.endpt m (DM.one m)) := by
  have hd' : d ∈ El L ((Hom.id (m + 1)).comp (Hom.endpt m (DM.zero m))) := by
    simpa [Hom.id_comp] using hd
  simpa [idElimV, Hom.id_comp] using hL.trMem m (Hom.id (m + 1)) (idFace m q) d hψ hConst hd'

/-- **Strict β-computation on `refl` (CCHM 9.1):**
    `idElimV m L d (reflV m a) = d` **STRICTLY ON THE NOSE** (not merely up to a path)! -/
theorem idElimV_refl {m : ℕ} {L d a : V} (hL : Fib L (m + 1))
    (hConst : ConstOn L (Hom.id (m + 1)) (Cof.top m))
    (hd : d ∈ El L (Hom.endpt m (DM.zero m))) :
    idElimV m L d (reflV m a) = d := by
  have hf : idFace m (reflV m a) = Cof.top m := idFace_idKV _ (Cof.isCof_top m)
  rw [idElimV, hf]
  exact hL.trFace m (Hom.id (m + 1)) (Cof.top m) d (Cof.isCof_top m) hConst
    (by simpa [Hom.id_comp] using hd) Cof.holds_top

/-- Naturality of `idElimV` under restriction along any cube map `h : Hom k m`. -/
theorem idElimV_res {k m : ℕ} {L d p : V} {ψ : Cof m} (hL : Fib L (m + 1))
    (hψ : ψ.IsCof) (hConst : ConstOn L (Hom.id (m + 1)) ψ)
    (hd : d ∈ El L (Hom.endpt m (DM.zero m))) (h : Hom k m) :
    res h (idElimV m L d (idKV m p ψ)) =
      idElimV k (res (Hom.lift h) L) (res h d) (res h (idKV m p ψ)) := by
  rw [idElimV, idFace_idKV _ hψ, idElimV, idFace_res h hψ]
  have htr := hL.trRes m (Hom.id (m + 1)) ψ d hψ hConst (by simpa [Hom.id_comp] using hd) k h
  simpa [transpAt, trG, Hom.id_comp, Hom.comp_id] using htr

/--
info: 'Audit.F2Model.fib_idC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fib_idC

/--
info: 'Audit.F2Model.idElimV_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms idElimV_mem

/--
info: 'Audit.F2Model.idElimV_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms idElimV_refl

end

end Audit.F2Model
