/-!
# A small ZFC-style universe of sets

A self-contained Aczel set model (`PSet` / `ZF`), without Mathlib, with ordered pairs,
separation, function graphs, dependent products, dependent sums, and a finite tower of
Grothendieck universes `Vt 0 ⊂ Vt 1 ⊂ Vt 2 ⊂ Vt 3 ⊂ Vt 4 ⊂ V` (`V := ZF.{5}`).
-/

namespace LyrenSoundness.SetModel

attribute [local instance] Classical.propDecidable

/-! ## Pre-sets and extensional equivalence -/

/-- Well-founded trees representing sets at universe level `u`. -/
inductive PSet : Type (u + 1)
  | mk (α : Type u) (A : α → PSet) : PSet

namespace PSet

/-- Extensional equivalence of pre-sets. -/
def Equiv : PSet.{u} → PSet.{u} → Prop
  | .mk _ A, .mk _ B =>
      (∀ a, ∃ b, Equiv (A a) (B b)) ∧ (∀ b, ∃ a, Equiv (A a) (B b))

theorem equiv_refl : ∀ x : PSet.{u}, Equiv x x
  | .mk _ A => ⟨fun a => ⟨a, equiv_refl (A a)⟩, fun a => ⟨a, equiv_refl (A a)⟩⟩

theorem equiv_symm : ∀ {x y : PSet.{u}}, Equiv x y → Equiv y x
  | .mk _ _, .mk _ _, ⟨h1, h2⟩ =>
      ⟨fun b => let ⟨a, ha⟩ := h2 b; ⟨a, equiv_symm ha⟩,
       fun a => let ⟨b, hb⟩ := h1 a; ⟨b, equiv_symm hb⟩⟩

theorem equiv_trans : ∀ {x y z : PSet.{u}}, Equiv x y → Equiv y z → Equiv x z
  | .mk _ _, .mk _ _, .mk _ _, ⟨h1, h2⟩, ⟨k1, k2⟩ =>
      ⟨fun a =>
        let ⟨b, hb⟩ := h1 a
        let ⟨c, hc⟩ := k1 b
        ⟨c, equiv_trans hb hc⟩,
       fun c =>
        let ⟨b, hb⟩ := k2 c
        let ⟨a, ha⟩ := h2 b
        ⟨a, equiv_trans ha hb⟩⟩

instance setoid : Setoid PSet.{u} where
  r := Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Membership on pre-sets. -/
def Mem (x : PSet.{u}) : PSet.{u} → Prop
  | .mk _ B => ∃ b, Equiv x (B b)

theorem mem_congr_left {x x' y : PSet.{u}} (h : Equiv x x') : Mem x y ↔ Mem x' y := by
  cases y with
  | mk _ B =>
    constructor <;> rintro ⟨b, hb⟩
    · exact ⟨b, equiv_trans (equiv_symm h) hb⟩
    · exact ⟨b, equiv_trans h hb⟩

theorem mem_congr_right {x y y' : PSet.{u}} (h : Equiv y y') : Mem x y ↔ Mem x y' := by
  cases y with
  | mk _ B =>
    cases y' with
    | mk _ C =>
      obtain ⟨h1, h2⟩ := h
      constructor <;> rintro ⟨i, hi⟩
      · obtain ⟨j, hj⟩ := h1 i
        exact ⟨j, equiv_trans hi hj⟩
      · obtain ⟨j, hj⟩ := h2 i
        exact ⟨j, equiv_trans hi (equiv_symm hj)⟩

/-- Embed a pre-set into the next universe level. -/
def embed : PSet.{u} → PSet.{u + 1}
  | .mk α A => .mk (ULift.{u + 1, u} α) (fun a => (A a.down).embed)

theorem equiv_embed : ∀ {x y : PSet.{u}}, Equiv x.embed y.embed ↔ Equiv x y
  | .mk _ A, .mk _ B => by
    simp only [embed, Equiv]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => let ⟨b, hb⟩ := h1 ⟨a⟩; ⟨b.down, equiv_embed.1 hb⟩,
             fun b => let ⟨a, ha⟩ := h2 ⟨b⟩; ⟨a.down, equiv_embed.1 ha⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun a => let ⟨b, hb⟩ := h1 a.down; ⟨⟨b⟩, equiv_embed.2 hb⟩,
             fun b => let ⟨a, ha⟩ := h2 b.down; ⟨⟨a⟩, equiv_embed.2 ha⟩⟩

theorem mem_embed {x y : PSet.{u}} : Mem x.embed y.embed ↔ Mem x y := by
  cases y with
  | mk _ B =>
    simp only [embed, Mem]
    constructor
    · rintro ⟨b, hb⟩; exact ⟨b.down, equiv_embed.1 hb⟩
    · rintro ⟨b, hb⟩; exact ⟨⟨b⟩, equiv_embed.2 hb⟩

end PSet

/-! ## Sets (`ZF`) -/

/-- Extensional sets at universe level `u`. -/
def ZF : Type (u + 1) := Quotient PSet.setoid.{u}

namespace ZF

/-- Quotient constructor for sets. -/
def mk (x : PSet.{u}) : ZF.{u} := Quotient.mk PSet.setoid x

/-- A chosen representative pre-set of a set. -/
noncomputable def out (x : ZF.{u}) : PSet.{u} :=
  Classical.choose (Quotient.exists_rep x)

theorem mk_out (x : ZF.{u}) : mk (out x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

/-- Membership on sets. -/
def Mem : ZF.{u} → ZF.{u} → Prop :=
  Quotient.lift₂ PSet.Mem fun _ _ _ _ h1 h2 =>
    propext ((PSet.mem_congr_left h1).trans (PSet.mem_congr_right h2))

instance : Membership ZF.{u} ZF.{u} := ⟨fun y x => Mem x y⟩

theorem mem_mk {x y : PSet.{u}} : mk x ∈ mk y ↔ PSet.Mem x y := Iff.rfl

/-- Extensionality: two sets are equal iff they have the same elements. -/
theorem ext {x y : ZF.{u}} (h : ∀ z : ZF.{u}, z ∈ x ↔ z ∈ y) : x = y := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      cases x with
      | mk α A =>
        cases y with
        | mk β B =>
          constructor
          · intro a
            have ha : mk (A a) ∈ mk (PSet.mk α A) := ⟨a, PSet.equiv_refl _⟩
            exact (h (mk (A a))).1 ha
          · intro b
            have hb : mk (B b) ∈ mk (PSet.mk β B) := ⟨b, PSet.equiv_refl _⟩
            obtain ⟨a, ha⟩ := (h (mk (B b))).2 hb
            exact ⟨a, PSet.equiv_symm ha⟩

/-- Construct a set from a small-indexed family of sets. -/
noncomputable def ofFn (α : Type u) (f : α → ZF.{u}) : ZF.{u} :=
  mk (PSet.mk α (fun a => out (f a)))

theorem mem_ofFn {α : Type u} {f : α → ZF.{u}} {z : ZF.{u}} :
    z ∈ ofFn α f ↔ ∃ a : α, z = f a := by
  induction z using Quotient.ind with
  | _ z =>
    change PSet.Mem z (PSet.mk α (fun a => out (f a))) ↔ _
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have h1 : mk z = mk (out (f a)) := Quotient.sound ha
      simpa [mk_out] using h1
    · rintro ⟨a, h⟩
      exact ⟨a, Quotient.exact (h.trans (mk_out (f a)).symm)⟩

/-! ### Small element type of a set -/

private def pIdx : PSet.{u} → Type u
  | .mk α _ => α

private def pFunc : (x : PSet.{u}) → pIdx x → PSet.{u}
  | .mk _ A, i => A i

private noncomputable def idxType (x : ZF.{u}) : Type u := pIdx (out x)

private noncomputable def idxVal (x : ZF.{u}) (i : idxType x) : ZF.{u} := mk (pFunc (out x) i)

private theorem mem_iff_idx {x z : ZF.{u}} : z ∈ x ↔ ∃ i : idxType x, z = idxVal x i := by
  have hx : z ∈ x ↔ z ∈ mk (out x) := by rw [mk_out]
  rw [hx]
  induction z using Quotient.ind with
  | _ z =>
    change PSet.Mem z (out x) ↔ _
    unfold idxType idxVal
    generalize out x = p
    cases p with
    | mk α A =>
      simp only [PSet.Mem, pIdx, pFunc]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, Quotient.sound hi⟩
      · rintro ⟨i, hi⟩; exact ⟨i, Quotient.exact hi⟩

private def idxSetoid (x : ZF.{u}) : Setoid (idxType x) where
  r i j := idxVal x i = idxVal x j
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- A `Type u` in bijection with the elements of `x : ZF.{u}`. -/
noncomputable def Elem (x : ZF.{u}) : Type u := Quotient (idxSetoid x)

/-- The set denoted by an element index. -/
noncomputable def val {x : ZF.{u}} : Elem x → ZF.{u} :=
  Quotient.lift (idxVal x) fun _ _ h => h

theorem val_mem {x : ZF.{u}} (e : Elem x) : val e ∈ x := by
  induction e using Quotient.ind with
  | _ i => exact mem_iff_idx.2 ⟨i, rfl⟩

theorem val_inj {x : ZF.{u}} {e₁ e₂ : Elem x} (h : val e₁ = val e₂) : e₁ = e₂ := by
  induction e₁ using Quotient.ind with
  | _ i =>
    induction e₂ using Quotient.ind with
    | _ j => exact Quotient.sound h

theorem mem_iff_elem {x z : ZF.{u}} : z ∈ x ↔ ∃ e : Elem x, val e = z := by
  rw [mem_iff_idx]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨Quotient.mk (idxSetoid x) i, rfl⟩
  · rintro ⟨e, rfl⟩
    induction e using Quotient.ind with
    | _ i => exact ⟨i, rfl⟩

/-- Convert a membership proof into an element of `Elem x`. -/
noncomputable def toElem {x z : ZF.{u}} (h : z ∈ x) : Elem x :=
  Classical.choose (mem_iff_elem.1 h)

theorem val_toElem {x z : ZF.{u}} (h : z ∈ x) : val (toElem h) = z :=
  Classical.choose_spec (mem_iff_elem.1 h)

/-! ### Basic set constructors -/

/-- The empty set `∅`. -/
noncomputable def empty : ZF.{u} := ofFn PEmpty PEmpty.elim

theorem not_mem_empty (z : ZF.{u}) : z ∉ (empty : ZF.{u}) := by
  rw [empty, mem_ofFn]
  rintro ⟨a, _⟩
  exact a.elim

/-- Unordered pair `{x, y}`. -/
noncomputable def upair (x y : ZF.{u}) : ZF.{u} :=
  ofFn (ULift Bool) (fun b => if b.down then x else y)

theorem mem_upair {x y z : ZF.{u}} : z ∈ upair x y ↔ z = x ∨ z = y := by
  rw [upair, mem_ofFn]
  constructor
  · rintro ⟨⟨b⟩, rfl⟩; cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨true⟩, rfl⟩
    · exact ⟨⟨false⟩, rfl⟩

theorem upair_eq_iff {a b c d : ZF.{u}} :
    upair a b = upair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a = c ∨ a = d := mem_upair.1 (h ▸ mem_upair.2 (.inl rfl))
    have hb : b = c ∨ b = d := mem_upair.1 (h ▸ mem_upair.2 (.inr rfl))
    have hc : c = a ∨ c = b := mem_upair.1 (h.symm ▸ mem_upair.2 (.inl rfl))
    have hd : d = a ∨ d = b := mem_upair.1 (h.symm ▸ mem_upair.2 (.inr rfl))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hc with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply ext; intro z; simp only [mem_upair]; exact Or.comm

/-- Singleton `{x}`. -/
noncomputable def singleton (x : ZF.{u}) : ZF.{u} := upair x x

theorem mem_singleton {x z : ZF.{u}} : z ∈ singleton x ↔ z = x := by
  simp [singleton, mem_upair]

theorem singleton_inj {x y : ZF.{u}} (h : singleton x = singleton y) : x = y :=
  mem_singleton.1 (h ▸ mem_singleton.2 (rfl : x = x))

/-- Kuratowski ordered pair `(x, y) = {{x}, {x, y}}`. -/
noncomputable def pair (x y : ZF.{u}) : ZF.{u} := upair (singleton x) (upair x y)

theorem pair_ne_empty (x y : ZF.{u}) : pair x y ≠ empty := by
  intro h
  exact not_mem_empty (singleton x) (h ▸ mem_upair.2 (.inl rfl))

theorem pair_inj {a b c d : ZF.{u}} (h : pair a b = pair c d) : a = c ∧ b = d := by
  rw [pair, pair, upair_eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hac := singleton_inj h1
    subst hac
    rw [upair_eq_iff] at h2
    rcases h2 with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · have hca : c = a := by
      have : c ∈ singleton a := by rw [h1]; exact mem_upair.2 (.inl rfl)
      exact mem_singleton.1 this
    have hda : d = a := by
      have : d ∈ singleton a := by rw [h1]; exact mem_upair.2 (.inr rfl)
      exact mem_singleton.1 this
    have hba : b = a := by
      have : b ∈ singleton c := by rw [← h2]; exact mem_upair.2 (.inr rfl)
      rw [mem_singleton.1 this, hca]
    exact ⟨hca.symm, hba.trans hda.symm⟩

/-- First projection of a Kuratowski pair (returns `empty` on non-pairs). -/
noncomputable def fst (p : ZF.{u}) : ZF.{u} :=
  if h : ∃ a b, p = pair a b then Classical.choose h else empty

/-- Second projection of a Kuratowski pair (returns `empty` on non-pairs). -/
noncomputable def snd (p : ZF.{u}) : ZF.{u} :=
  if h : ∃ b a, p = pair a b then Classical.choose h else empty

theorem fst_pair (a b : ZF.{u}) : fst (pair a b) = a := by
  have h : ∃ a' b', pair a b = pair a' b' := ⟨a, b, rfl⟩
  unfold fst
  rw [dif_pos h]
  obtain ⟨b', hb'⟩ := Classical.choose_spec h
  exact (pair_inj hb').1.symm

theorem snd_pair (a b : ZF.{u}) : snd (pair a b) = b := by
  have h : ∃ b' a', pair a b = pair a' b' := ⟨b, a, rfl⟩
  unfold snd
  rw [dif_pos h]
  obtain ⟨a', ha'⟩ := Classical.choose_spec h
  exact (pair_inj ha').2.symm

/-- Separation `{z ∈ x | P z}`. -/
noncomputable def sep (P : ZF.{u} → Prop) (x : ZF.{u}) : ZF.{u} :=
  ofFn { e : Elem x // P (val e) } (fun e => val e.1)

theorem mem_sep {P : ZF.{u} → Prop} {x z : ZF.{u}} : z ∈ sep P x ↔ z ∈ x ∧ P z := by
  rw [sep, mem_ofFn]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩; exact ⟨val_mem e, he⟩
  · rintro ⟨hz, hp⟩
    exact ⟨⟨toElem hz, by rwa [val_toElem]⟩, (val_toElem hz).symm⟩

/-- The graph `{(x, f x) | x ∈ D}` of a function on `D`. -/
noncomputable def graph (D : ZF.{u}) (f : ZF.{u} → ZF.{u}) : ZF.{u} :=
  ofFn (Elem D) (fun e => pair (val e) (f (val e)))

theorem mem_graph {D : ZF.{u}} {f : ZF.{u} → ZF.{u}} {z : ZF.{u}} :
    z ∈ graph D f ↔ ∃ x ∈ D, z = pair x (f x) := by
  rw [graph, mem_ofFn]
  constructor
  · rintro ⟨e, rfl⟩; exact ⟨val e, val_mem e, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨toElem hx, by rw [val_toElem]⟩

theorem pair_mem_graph {D : ZF.{u}} {f : ZF.{u} → ZF.{u}} {x y : ZF.{u}} :
    pair x y ∈ graph D f ↔ x ∈ D ∧ y = f x := by
  rw [mem_graph]
  constructor
  · rintro ⟨x', hx', h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj h
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem graph_congr {D : ZF.{u}} {f g : ZF.{u} → ZF.{u}} (h : ∀ x ∈ D, f x = g x) :
    graph D f = graph D g := by
  apply ext; intro z; simp only [mem_graph]
  constructor <;> rintro ⟨x, hx, rfl⟩
  · exact ⟨x, hx, by rw [h x hx]⟩
  · exact ⟨x, hx, by rw [h x hx]⟩

theorem graph_inj {D D' : ZF.{u}} {f f' : ZF.{u} → ZF.{u}} (h : graph D f = graph D' f') :
    D = D' ∧ ∀ x ∈ D, f x = f' x := by
  have h1 : ∀ x ∈ D, x ∈ D' ∧ f x = f' x := fun x hx =>
    pair_mem_graph.1 (h ▸ pair_mem_graph.2 ⟨hx, rfl⟩)
  have h2 : ∀ x ∈ D', x ∈ D := fun x hx =>
    (pair_mem_graph.1 (h.symm ▸ pair_mem_graph.2 ⟨hx, rfl⟩)).1
  exact ⟨ext fun x => ⟨fun hx => (h1 x hx).1, h2 x⟩, fun x hx => (h1 x hx).2⟩

/-- Graph lookup: the unique `y` with `(x, y) ∈ g`, or `empty`. -/
noncomputable def lookup (g x : ZF.{u}) : ZF.{u} :=
  if h : ∃ y, pair x y ∈ g then Classical.choose h else empty

theorem lookup_graph {D : ZF.{u}} {f : ZF.{u} → ZF.{u}} {x : ZF.{u}} (hx : x ∈ D) :
    lookup (graph D f) x = f x := by
  have h : ∃ y, pair x y ∈ graph D f := ⟨f x, pair_mem_graph.2 ⟨hx, rfl⟩⟩
  unfold lookup
  rw [dif_pos h]
  exact (pair_mem_graph.1 (Classical.choose_spec h)).2

theorem lookup_graph_not_mem {D : ZF.{u}} {f : ZF.{u} → ZF.{u}} {x : ZF.{u}} (hx : x ∉ D) :
    lookup (graph D f) x = empty := by
  unfold lookup
  rw [dif_neg]
  rintro ⟨y, hy⟩
  exact hx (pair_mem_graph.1 hy).1

/-- Encoding of natural numbers as distinct sets (used for tags and universe levels). -/
noncomputable def natV : Nat → ZF.{u}
  | 0 => empty
  | n + 1 => pair empty (natV n)

theorem natV_inj : ∀ {m n : Nat}, natV.{u} m = natV.{u} n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h.symm (pair_ne_empty _ _)
  | _ + 1, 0, h => absurd h (pair_ne_empty _ _)
  | _ + 1, _ + 1, h => congrArg Nat.succ (natV_inj (pair_inj h).2)

/-- The set `ω = {natV n | n : Nat}` of all encoded natural numbers. -/
noncomputable def natSet : ZF.{u} := ofFn (ULift.{u, 0} Nat) (fun n => natV n.down)

theorem mem_natSet {z : ZF.{u}} : z ∈ natSet.{u} ↔ ∃ n : Nat, z = natV n := by
  rw [natSet, mem_ofFn]
  exact ⟨fun ⟨⟨n⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨⟨n⟩, h⟩⟩

/-- Image (replacement) `{f x | x ∈ D}`. -/
noncomputable def replace (D : ZF.{u}) (f : ZF.{u} → ZF.{u}) : ZF.{u} :=
  ofFn (Elem D) (fun e => f (val e))

theorem mem_replace {D : ZF.{u}} {f : ZF.{u} → ZF.{u}} {z : ZF.{u}} :
    z ∈ replace D f ↔ ∃ x ∈ D, z = f x := by
  rw [replace, mem_ofFn]
  constructor
  · rintro ⟨e, rfl⟩; exact ⟨val e, val_mem e, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨toElem hx, by rw [val_toElem]⟩

/-- Union `⋃ x = {z | ∃ y ∈ x, z ∈ y}`. -/
noncomputable def sUnion (x : ZF.{u}) : ZF.{u} :=
  ofFn (Σ e : Elem x, Elem (val e)) (fun p => val p.2)

theorem mem_sUnion {x z : ZF.{u}} : z ∈ sUnion x ↔ ∃ y ∈ x, z ∈ y := by
  rw [sUnion, mem_ofFn]
  constructor
  · rintro ⟨⟨e, e'⟩, rfl⟩; exact ⟨val e, val_mem e, val_mem e'⟩
  · rintro ⟨y, hy, hzy⟩
    refine ⟨⟨toElem hy, toElem (by rwa [val_toElem hy])⟩, ?_⟩
    rw [val_toElem]

/-- Binary union `x ∪ y`. -/
noncomputable def union (x y : ZF.{u}) : ZF.{u} := sUnion (upair x y)

theorem mem_union {x y z : ZF.{u}} : z ∈ union x y ↔ z ∈ x ∨ z ∈ y := by
  rw [union, mem_sUnion]
  constructor
  · rintro ⟨w, hw, hzw⟩
    rcases mem_upair.1 hw with rfl | rfl
    · exact .inl hzw
    · exact .inr hzw
  · rintro (h | h)
    · exact ⟨x, mem_upair.2 (.inl rfl), h⟩
    · exact ⟨y, mem_upair.2 (.inr rfl), h⟩

/-- Tagged function value: `(tag, graph D f)` (never `empty`). -/
noncomputable def lamV (tag D : ZF.{u}) (f : ZF.{u} → ZF.{u}) : ZF.{u} :=
  pair tag (graph D f)

/-- Dependent function space `{ lamV tag D f | ∀ x ∈ D, f x ∈ E x }`. -/
noncomputable def piEl (tag D : ZF.{u}) (E : ZF.{u} → ZF.{u}) : ZF.{u} :=
  ofFn (∀ e : Elem D, Elem (E (val e))) fun f =>
    lamV tag D fun x => if h : x ∈ D then val (f (toElem h)) else empty

theorem mem_piEl {tag D : ZF.{u}} {E : ZF.{u} → ZF.{u}} {v : ZF.{u}} :
    v ∈ piEl tag D E ↔ ∃ f : ZF.{u} → ZF.{u}, (∀ x ∈ D, f x ∈ E x) ∧ v = lamV tag D f := by
  rw [piEl, mem_ofFn]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun x => if h : x ∈ D then val (f (toElem h)) else empty, ?_, rfl⟩
    intro x hx
    dsimp only
    rw [dif_pos hx]
    have hE : E (val (toElem hx)) = E x := congrArg E (val_toElem hx)
    exact hE ▸ val_mem (f (toElem hx))
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun e => toElem (hf (val e) (val_mem e)), ?_⟩
    unfold lamV
    congr 1
    apply graph_congr
    intro x hx
    rw [dif_pos hx, val_toElem, val_toElem]

/-- Tagged pair value: `(tag, (a, b))` (never `empty`). -/
noncomputable def pairV (tag a b : ZF.{u}) : ZF.{u} :=
  pair tag (pair a b)

/-- Dependent pair space `{ pairV tag x y | x ∈ D, y ∈ E x }`. -/
noncomputable def sigmaEl (tag D : ZF.{u}) (E : ZF.{u} → ZF.{u}) : ZF.{u} :=
  ofFn (Σ e : Elem D, Elem (E (val e))) fun ⟨e, e'⟩ => pairV tag (val e) (val e')

theorem mem_sigmaEl {tag D : ZF.{u}} {E : ZF.{u} → ZF.{u}} {v : ZF.{u}} :
    v ∈ sigmaEl tag D E ↔ ∃ x ∈ D, ∃ y ∈ E x, v = pairV tag x y := by
  rw [sigmaEl, mem_ofFn]
  constructor
  · rintro ⟨⟨e, e'⟩, rfl⟩; exact ⟨val e, val_mem e, val e', val_mem e', rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨⟨toElem hx, toElem (by rwa [val_toElem hx])⟩, ?_⟩
    simp only [pairV, val_toElem]

/-! ### Universe embeddings and the finite tower -/

/-- Embed `ZF.{u}` into `ZF.{u + 1}`. -/
def embed : ZF.{u} → ZF.{u + 1} :=
  Quotient.lift (fun x => mk x.embed) fun _ _ h => Quotient.sound (PSet.equiv_embed.2 h)

theorem mem_embed {x y : ZF.{u}} : embed x ∈ embed y ↔ x ∈ y := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y => exact PSet.mem_embed

theorem embed_inj {x y : ZF.{u}} (h : embed x = embed y) : x = y := by
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y => exact Quotient.sound (PSet.equiv_embed.1 (Quotient.exact h))

theorem mem_embed_range {x : ZF.{u}} {z : ZF.{u + 1}} (h : z ∈ embed x) :
    ∃ y : ZF.{u}, y ∈ x ∧ z = embed y := by
  induction x using Quotient.ind with
  | _ x =>
    induction z using Quotient.ind with
    | _ z =>
      cases x with
      | mk α A =>
        obtain ⟨⟨a⟩, ha⟩ := h
        exact ⟨mk (A a), ⟨a, PSet.equiv_refl _⟩, Quotient.sound ha⟩

/-- The Grothendieck universe `V_u` as a set in `ZF.{u + 1}`. -/
noncomputable def univSet : ZF.{u + 1} := ofFn ZF.{u} embed

theorem mem_univSet {z : ZF.{u + 1}} : z ∈ univSet.{u} ↔ ∃ x : ZF.{u}, z = embed x :=
  mem_ofFn

theorem embed_empty : embed empty.{u} = empty.{u + 1} := by
  apply ext; intro z
  constructor
  · intro hz; obtain ⟨y, hy, _⟩ := mem_embed_range hz; exact absurd hy (not_mem_empty y)
  · intro hz; exact absurd hz (not_mem_empty z)

theorem embed_upair (x y : ZF.{u}) : embed (upair x y) = upair (embed x) (embed y) := by
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_embed_range hz
    rcases mem_upair.1 hw with rfl | rfl <;> exact mem_upair.2 (by simp)
  · intro hz
    rcases mem_upair.1 hz with rfl | rfl <;> exact mem_embed.2 (mem_upair.2 (by simp))

theorem embed_singleton (x : ZF.{u}) : embed (singleton x) = singleton (embed x) :=
  embed_upair x x

theorem embed_pair (x y : ZF.{u}) : embed (pair x y) = pair (embed x) (embed y) := by
  simp only [pair, embed_upair, embed_singleton]

theorem embed_natV : ∀ n : Nat, embed (natV.{u} n) = natV.{u + 1} n
  | 0 => embed_empty
  | n + 1 => by simp only [natV, embed_pair, embed_empty, embed_natV n]

theorem embed_natSet : embed natSet.{u} = natSet.{u + 1} := by
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_embed_range hz
    obtain ⟨n, rfl⟩ := mem_natSet.1 hw
    exact mem_natSet.2 ⟨n, embed_natV n⟩
  · intro hz
    obtain ⟨n, rfl⟩ := mem_natSet.1 hz
    rw [← embed_natV n]
    exact mem_embed.2 (mem_natSet.2 ⟨n, rfl⟩)

theorem embed_replace (D : ZF.{u}) (f : ZF.{u} → ZF.{u}) (F : ZF.{u + 1} → ZF.{u + 1})
    (hf : ∀ x ∈ D, F (embed x) = embed (f x)) :
    embed (replace D f) = replace (embed D) F := by
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_embed_range hz
    obtain ⟨x, hx, rfl⟩ := mem_replace.1 hw
    exact mem_replace.2 ⟨embed x, mem_embed.2 hx, (hf x hx).symm⟩
  · intro hz
    obtain ⟨x', hx', rfl⟩ := mem_replace.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_embed_range hx'
    rw [hf x hx]
    exact mem_embed.2 (mem_replace.2 ⟨x, hx, rfl⟩)

theorem embed_sUnion (x : ZF.{u}) : embed (sUnion x) = sUnion (embed x) := by
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_embed_range hz
    obtain ⟨y, hy, hwy⟩ := mem_sUnion.1 hw
    exact mem_sUnion.2 ⟨embed y, mem_embed.2 hy, mem_embed.2 hwy⟩
  · intro hz
    obtain ⟨y', hy', hzy'⟩ := mem_sUnion.1 hz
    obtain ⟨y, hy, rfl⟩ := mem_embed_range hy'
    obtain ⟨w, hwy, rfl⟩ := mem_embed_range hzy'
    exact mem_embed.2 (mem_sUnion.2 ⟨y, hy, hwy⟩)

theorem embed_sep (P : ZF.{u + 1} → Prop) (x : ZF.{u}) :
    embed (sep (fun y => P (embed y)) x) = sep P (embed x) := by
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_embed_range hz
    obtain ⟨hwx, hpw⟩ := mem_sep.1 hw
    exact mem_sep.2 ⟨mem_embed.2 hwx, hpw⟩
  · intro hz
    obtain ⟨hzx, hpz⟩ := mem_sep.1 hz
    obtain ⟨w, hwx, rfl⟩ := mem_embed_range hzx
    exact mem_embed.2 (mem_sep.2 ⟨hwx, hpz⟩)

theorem embed_graph (D : ZF.{u}) (f : ZF.{u} → ZF.{u}) (F : ZF.{u + 1} → ZF.{u + 1})
    (hf : ∀ x ∈ D, F (embed x) = embed (f x)) :
    embed (graph D f) = graph (embed D) F := by
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_embed_range hz
    obtain ⟨x, hx, rfl⟩ := mem_graph.1 hw
    exact mem_graph.2 ⟨embed x, mem_embed.2 hx, by rw [embed_pair, hf x hx]⟩
  · intro hz
    obtain ⟨x', hx', rfl⟩ := mem_graph.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_embed_range hx'
    rw [hf x hx, ← embed_pair]
    exact mem_embed.2 (mem_graph.2 ⟨x, hx, rfl⟩)

theorem embed_lamV (tag D : ZF.{u}) (f : ZF.{u} → ZF.{u}) (F : ZF.{u + 1} → ZF.{u + 1})
    (hf : ∀ x ∈ D, F (embed x) = embed (f x)) :
    embed (lamV tag D f) = lamV (embed tag) (embed D) F := by
  simp only [lamV, embed_pair, embed_graph D f F hf]

theorem embed_pairV (tag x y : ZF.{u}) :
    embed (pairV tag x y) = pairV (embed tag) (embed x) (embed y) := by
  simp only [pairV, embed_pair]

theorem embed_piEl (tag D : ZF.{u}) (e : ZF.{u} → ZF.{u}) (E : ZF.{u + 1} → ZF.{u + 1})
    (hE : ∀ x ∈ D, E (embed x) = embed (e x)) :
    embed (piEl tag D e) = piEl (embed tag) (embed D) E := by
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_embed_range hz
    obtain ⟨f, hf, rfl⟩ := mem_piEl.1 hw
    let F : ZF.{u + 1} → ZF.{u + 1} := fun x' =>
      if h : ∃ x ∈ D, x' = embed x then embed (f (Classical.choose h)) else empty
    have hF : ∀ x ∈ D, F (embed x) = embed (f x) := by
      intro x hx
      have hex : ∃ y ∈ D, embed x = embed y := ⟨x, hx, rfl⟩
      simp only [F, dif_pos hex]
      have ⟨_, hEq⟩ := Classical.choose_spec hex
      exact congrArg (fun y => embed (f y)) (embed_inj hEq).symm
    refine mem_piEl.2 ⟨F, ?_, embed_lamV tag D f F hF⟩
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := mem_embed_range hx'
    rw [hF x hx, hE x hx]
    exact mem_embed.2 (hf x hx)
  · intro hz
    obtain ⟨F, hF, rfl⟩ := mem_piEl.1 hz
    have hpre : ∀ x ∈ D, ∃ y, y ∈ e x ∧ F (embed x) = embed y := fun x hx => by
      have hm : F (embed x) ∈ embed (e x) := by
        rw [← hE x hx]; exact hF (embed x) (mem_embed.2 hx)
      exact mem_embed_range hm
    let f : ZF.{u} → ZF.{u} := fun x =>
      if h : x ∈ D then Classical.choose (hpre x h) else empty
    have hf_mem : ∀ x ∈ D, f x ∈ e x := fun x hx => by
      simp only [f, dif_pos hx]; exact (Classical.choose_spec (hpre x hx)).1
    have hf_eq : ∀ x ∈ D, F (embed x) = embed (f x) := fun x hx => by
      simp only [f, dif_pos hx]; exact (Classical.choose_spec (hpre x hx)).2
    rw [← embed_lamV tag D f F hf_eq]
    exact mem_embed.2 (mem_piEl.2 ⟨f, hf_mem, rfl⟩)

theorem embed_sigmaEl (tag D : ZF.{u}) (e : ZF.{u} → ZF.{u}) (E : ZF.{u + 1} → ZF.{u + 1})
    (hE : ∀ x ∈ D, E (embed x) = embed (e x)) :
    embed (sigmaEl tag D e) = sigmaEl (embed tag) (embed D) E := by
  apply ext; intro z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_embed_range hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sigmaEl.1 hw
    rw [embed_pairV]
    refine mem_sigmaEl.2 ⟨embed x, mem_embed.2 hx, embed y, ?_, rfl⟩
    rw [hE x hx]; exact mem_embed.2 hy
  · intro hz
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_sigmaEl.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_embed_range hx'
    rw [hE x hx] at hy'
    obtain ⟨y, hy, rfl⟩ := mem_embed_range hy'
    rw [← embed_pairV]
    exact mem_embed.2 (mem_sigmaEl.2 ⟨x, hx, y, hy, rfl⟩)

end ZF

/-! ## The ambient set universe `V` and its 5-level Grothendieck tower -/

/-- Ambient universe of values (`ZF.{5}`), holding levels `0` through `4` as sets. -/
abbrev V := ZF.{5}

/-- A set `U : V` is a Grothendieck-like level closed under our set constructors. -/
structure Level (U : V) : Prop where
  empty_mem : ZF.empty ∈ U
  natV_mem : ∀ n, ZF.natV n ∈ U
  natSet_mem : ZF.natSet ∈ U
  upair_mem : ∀ {x y}, x ∈ U → y ∈ U → ZF.upair x y ∈ U
  pair_mem : ∀ {x y}, x ∈ U → y ∈ U → ZF.pair x y ∈ U
  sep_mem : ∀ (P : V → Prop) {x}, x ∈ U → ZF.sep P x ∈ U
  replace_mem : ∀ {D} {F : V → V}, D ∈ U → (∀ x ∈ D, F x ∈ U) → ZF.replace D F ∈ U
  sUnion_mem : ∀ {x}, x ∈ U → ZF.sUnion x ∈ U
  graph_mem : ∀ {D} {F : V → V}, D ∈ U → (∀ x ∈ D, F x ∈ U) → ZF.graph D F ∈ U
  piEl_mem : ∀ {tag D} {E : V → V}, tag ∈ U → D ∈ U → (∀ x ∈ D, E x ∈ U) → ZF.piEl tag D E ∈ U
  sigmaEl_mem : ∀ {tag D} {E : V → V}, tag ∈ U → D ∈ U → (∀ x ∈ D, E x ∈ U) → ZF.sigmaEl tag D E ∈ U
  trans_mem : ∀ {x y}, x ∈ y → y ∈ U → x ∈ U

theorem Level.singleton_mem {U : V} (hU : Level U) {x : V} (hx : x ∈ U) : ZF.singleton x ∈ U :=
  hU.upair_mem hx hx

theorem Level.union_mem {U : V} (hU : Level U) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    ZF.union x y ∈ U :=
  hU.sUnion_mem (hU.upair_mem hx hy)

/-- An embedding between set universes preserving all our constructors. -/
private structure Embed (e : ZF.{u} → ZF.{v}) : Prop where
  inj : ∀ {x y}, e x = e y → x = y
  mem : ∀ {x y}, e x ∈ e y ↔ x ∈ y
  range : ∀ {x z}, z ∈ e x → ∃ y, y ∈ x ∧ z = e y
  empty : e ZF.empty = ZF.empty
  natV : ∀ n, e (ZF.natV n) = ZF.natV n
  natSet : e ZF.natSet = ZF.natSet
  upair : ∀ x y, e (ZF.upair x y) = ZF.upair (e x) (e y)
  pair : ∀ x y, e (ZF.pair x y) = ZF.pair (e x) (e y)
  sep : ∀ (P : ZF.{v} → Prop) x, e (ZF.sep (fun y => P (e y)) x) = ZF.sep P (e x)
  replace : ∀ D f F, (∀ x ∈ D, F (e x) = e (f x)) → e (ZF.replace D f) = ZF.replace (e D) F
  sUnion : ∀ x, e (ZF.sUnion x) = ZF.sUnion (e x)
  graph : ∀ D f F, (∀ x ∈ D, F (e x) = e (f x)) → e (ZF.graph D f) = ZF.graph (e D) F
  piEl : ∀ tag D f E, (∀ x ∈ D, E (e x) = e (f x)) →
    e (ZF.piEl tag D f) = ZF.piEl (e tag) (e D) E
  sigmaEl : ∀ tag D f E, (∀ x ∈ D, E (e x) = e (f x)) →
    e (ZF.sigmaEl tag D f) = ZF.sigmaEl (e tag) (e D) E

private theorem embed_step : Embed (ZF.embed : ZF.{u} → ZF.{u + 1}) where
  inj := ZF.embed_inj
  mem := ZF.mem_embed
  range := ZF.mem_embed_range
  empty := ZF.embed_empty
  natV := ZF.embed_natV
  natSet := ZF.embed_natSet
  upair := ZF.embed_upair
  pair := ZF.embed_pair
  sep := ZF.embed_sep
  replace := ZF.embed_replace
  sUnion := ZF.embed_sUnion
  graph := ZF.embed_graph
  piEl := ZF.embed_piEl
  sigmaEl := ZF.embed_sigmaEl

private theorem embed_comp {e₁ : ZF.{u} → ZF.{v}} {e₂ : ZF.{v} → ZF.{w}}
    (h₁ : Embed e₁) (h₂ : Embed e₂) : Embed (fun x => e₂ (e₁ x)) where
  inj h := h₁.inj (h₂.inj h)
  mem := h₂.mem.trans h₁.mem
  range h := by
    obtain ⟨y, hy, rfl⟩ := h₂.range h
    obtain ⟨z, hz, rfl⟩ := h₁.range hy
    exact ⟨z, hz, rfl⟩
  empty := by rw [h₁.empty, h₂.empty]
  natV n := by rw [h₁.natV, h₂.natV]
  natSet := by rw [h₁.natSet, h₂.natSet]
  upair x y := by rw [h₁.upair, h₂.upair]
  pair x y := by rw [h₁.pair, h₂.pair]
  sep P x := by rw [← h₂.sep P (e₁ x), ← h₁.sep (fun y => P (e₂ y)) x]
  replace D f F hf := by
    let G : ZF.{v} → ZF.{v} := fun y =>
      if h : ∃ x ∈ D, y = e₁ x then e₁ (f (Classical.choose h)) else ZF.empty
    have hG : ∀ x ∈ D, G (e₁ x) = e₁ (f x) := fun x hx => by
      have hex : ∃ x' ∈ D, e₁ x = e₁ x' := ⟨x, hx, rfl⟩
      simp only [G, dif_pos hex]
      exact congrArg (fun z => e₁ (f z)) (h₁.inj (Classical.choose_spec hex).2).symm
    rw [h₁.replace D f G hG, h₂.replace (e₁ D) G F]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h₁.range hy
    rw [hG x hx, hf x hx]
  sUnion x := by rw [h₁.sUnion, h₂.sUnion]
  graph D f F hf := by
    let G : ZF.{v} → ZF.{v} := fun y =>
      if h : ∃ x ∈ D, y = e₁ x then e₁ (f (Classical.choose h)) else ZF.empty
    have hG : ∀ x ∈ D, G (e₁ x) = e₁ (f x) := fun x hx => by
      have hex : ∃ x' ∈ D, e₁ x = e₁ x' := ⟨x, hx, rfl⟩
      simp only [G, dif_pos hex]
      exact congrArg (fun z => e₁ (f z)) (h₁.inj (Classical.choose_spec hex).2).symm
    rw [h₁.graph D f G hG, h₂.graph (e₁ D) G F]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h₁.range hy
    rw [hG x hx, hf x hx]
  piEl tag D f E hE := by
    let G : ZF.{v} → ZF.{v} := fun y =>
      if h : ∃ x ∈ D, y = e₁ x then e₁ (f (Classical.choose h)) else ZF.empty
    have hG : ∀ x ∈ D, G (e₁ x) = e₁ (f x) := fun x hx => by
      have hex : ∃ x' ∈ D, e₁ x = e₁ x' := ⟨x, hx, rfl⟩
      simp only [G, dif_pos hex]
      exact congrArg (fun z => e₁ (f z)) (h₁.inj (Classical.choose_spec hex).2).symm
    rw [h₁.piEl tag D f G hG, h₂.piEl (e₁ tag) (e₁ D) G E]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h₁.range hy
    rw [hG x hx, hE x hx]
  sigmaEl tag D f E hE := by
    let G : ZF.{v} → ZF.{v} := fun y =>
      if h : ∃ x ∈ D, y = e₁ x then e₁ (f (Classical.choose h)) else ZF.empty
    have hG : ∀ x ∈ D, G (e₁ x) = e₁ (f x) := fun x hx => by
      have hex : ∃ x' ∈ D, e₁ x = e₁ x' := ⟨x, hx, rfl⟩
      simp only [G, dif_pos hex]
      exact congrArg (fun z => e₁ (f z)) (h₁.inj (Classical.choose_spec hex).2).symm
    rw [h₁.sigmaEl tag D f G hG, h₂.sigmaEl (e₁ tag) (e₁ D) G E]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h₁.range hy
    rw [hG x hx, hE x hx]

/-- Any set of the form `e (univSet.{u})` is a `Level`. -/
private theorem level_of_embed {e : ZF.{u} → V} (he : Embed e) {U : V}
    (hU : ∀ z : V, z ∈ U ↔ ∃ x : ZF.{u}, z = e x) : Level U where
  empty_mem := (hU _).2 ⟨ZF.empty, he.empty.symm⟩
  natV_mem n := (hU _).2 ⟨ZF.natV n, (he.natV n).symm⟩
  natSet_mem := (hU _).2 ⟨ZF.natSet, he.natSet.symm⟩
  upair_mem := by
    intro _ _ hx hy
    obtain ⟨x, rfl⟩ := (hU _).1 hx
    obtain ⟨y, rfl⟩ := (hU _).1 hy
    exact (hU _).2 ⟨ZF.upair x y, (he.upair x y).symm⟩
  pair_mem := by
    intro _ _ hx hy
    obtain ⟨x, rfl⟩ := (hU _).1 hx
    obtain ⟨y, rfl⟩ := (hU _).1 hy
    exact (hU _).2 ⟨ZF.pair x y, (he.pair x y).symm⟩
  sep_mem := by
    intro P _ hx
    obtain ⟨x, rfl⟩ := (hU _).1 hx
    exact (hU _).2 ⟨ZF.sep (fun y => P (e y)) x, (he.sep P x).symm⟩
  replace_mem := by
    intro _ F hD hF
    obtain ⟨D, rfl⟩ := (hU _).1 hD
    have hpre : ∀ x ∈ D, ∃ y : ZF.{u}, F (e x) = e y := fun x hx =>
      (hU _).1 (hF (e x) (he.mem.2 hx))
    let f : ZF.{u} → ZF.{u} := fun x => if h : x ∈ D then Classical.choose (hpre x h) else ZF.empty
    have hf : ∀ x ∈ D, F (e x) = e (f x) := fun x hx => by
      simp only [f, dif_pos hx]; exact Classical.choose_spec (hpre x hx)
    exact (hU _).2 ⟨ZF.replace D f, (he.replace D f F hf).symm⟩
  sUnion_mem := by
    intro _ hx
    obtain ⟨x, rfl⟩ := (hU _).1 hx
    exact (hU _).2 ⟨ZF.sUnion x, (he.sUnion x).symm⟩
  graph_mem := by
    intro _ F hD hF
    obtain ⟨D, rfl⟩ := (hU _).1 hD
    have hpre : ∀ x ∈ D, ∃ y : ZF.{u}, F (e x) = e y := fun x hx =>
      (hU _).1 (hF (e x) (he.mem.2 hx))
    let f : ZF.{u} → ZF.{u} := fun x => if h : x ∈ D then Classical.choose (hpre x h) else ZF.empty
    have hf : ∀ x ∈ D, F (e x) = e (f x) := fun x hx => by
      simp only [f, dif_pos hx]; exact Classical.choose_spec (hpre x hx)
    exact (hU _).2 ⟨ZF.graph D f, (he.graph D f F hf).symm⟩
  piEl_mem := by
    intro _ _ E htag hD hE
    obtain ⟨tag, rfl⟩ := (hU _).1 htag
    obtain ⟨D, rfl⟩ := (hU _).1 hD
    have hpre : ∀ x ∈ D, ∃ y : ZF.{u}, E (e x) = e y := fun x hx =>
      (hU _).1 (hE (e x) (he.mem.2 hx))
    let f : ZF.{u} → ZF.{u} := fun x => if h : x ∈ D then Classical.choose (hpre x h) else ZF.empty
    have hf : ∀ x ∈ D, E (e x) = e (f x) := fun x hx => by
      simp only [f, dif_pos hx]; exact Classical.choose_spec (hpre x hx)
    exact (hU _).2 ⟨ZF.piEl tag D f, (he.piEl tag D f E hf).symm⟩
  sigmaEl_mem := by
    intro _ _ E htag hD hE
    obtain ⟨tag, rfl⟩ := (hU _).1 htag
    obtain ⟨D, rfl⟩ := (hU _).1 hD
    have hpre : ∀ x ∈ D, ∃ y : ZF.{u}, E (e x) = e y := fun x hx =>
      (hU _).1 (hE (e x) (he.mem.2 hx))
    let f : ZF.{u} → ZF.{u} := fun x => if h : x ∈ D then Classical.choose (hpre x h) else ZF.empty
    have hf : ∀ x ∈ D, E (e x) = e (f x) := fun x hx => by
      simp only [f, dif_pos hx]; exact Classical.choose_spec (hpre x hx)
    exact (hU _).2 ⟨ZF.sigmaEl tag D f, (he.sigmaEl tag D f E hf).symm⟩
  trans_mem := by
    intro _ _ hxy hy
    obtain ⟨y, rfl⟩ := (hU _).1 hy
    obtain ⟨x, _, rfl⟩ := he.range hxy
    exact (hU _).2 ⟨x, rfl⟩

/-! ### Embeddings of levels 0..4 into `V = ZF.{5}` -/

private def e4 (x : ZF.{4}) : V := ZF.embed x
private def e3 (x : ZF.{3}) : V := e4 (ZF.embed x)
private def e2 (x : ZF.{2}) : V := e3 (ZF.embed x)
private def e1 (x : ZF.{1}) : V := e2 (ZF.embed x)
private def e0 (x : ZF.{0}) : V := e1 (ZF.embed x)

private theorem he4 : Embed e4 := embed_step
private theorem he3 : Embed e3 := embed_comp (e₁ := ZF.embed) embed_step he4
private theorem he2 : Embed e2 := embed_comp (e₁ := ZF.embed) embed_step he3
private theorem he1 : Embed e1 := embed_comp (e₁ := ZF.embed) embed_step he2
private theorem he0 : Embed e0 := embed_comp (e₁ := ZF.embed) embed_step he1

/-- The `l`-th Grothendieck universe in `V` (`l = 0, 1, 2, 3, 4`). -/
noncomputable def Vt : Nat → V
  | 0 => e1 ZF.univSet.{0}
  | 1 => e2 ZF.univSet.{1}
  | 2 => e3 ZF.univSet.{2}
  | 3 => e4 ZF.univSet.{3}
  | _ => ZF.univSet.{4}

private theorem mem_Vt0 {z : V} : z ∈ Vt 0 ↔ ∃ x : ZF.{0}, z = e0 x := by
  constructor
  · intro h; obtain ⟨y, hy, rfl⟩ := he1.range h; obtain ⟨x, rfl⟩ := ZF.mem_univSet.1 hy; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact he1.mem.2 (ZF.mem_univSet.2 ⟨x, rfl⟩)

private theorem mem_Vt1 {z : V} : z ∈ Vt 1 ↔ ∃ x : ZF.{1}, z = e1 x := by
  constructor
  · intro h; obtain ⟨y, hy, rfl⟩ := he2.range h; obtain ⟨x, rfl⟩ := ZF.mem_univSet.1 hy; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact he2.mem.2 (ZF.mem_univSet.2 ⟨x, rfl⟩)

private theorem mem_Vt2 {z : V} : z ∈ Vt 2 ↔ ∃ x : ZF.{2}, z = e2 x := by
  constructor
  · intro h; obtain ⟨y, hy, rfl⟩ := he3.range h; obtain ⟨x, rfl⟩ := ZF.mem_univSet.1 hy; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact he3.mem.2 (ZF.mem_univSet.2 ⟨x, rfl⟩)

private theorem mem_Vt3 {z : V} : z ∈ Vt 3 ↔ ∃ x : ZF.{3}, z = e3 x := by
  constructor
  · intro h; obtain ⟨y, hy, rfl⟩ := he4.range h; obtain ⟨x, rfl⟩ := ZF.mem_univSet.1 hy; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact he4.mem.2 (ZF.mem_univSet.2 ⟨x, rfl⟩)

private theorem mem_Vt4 {z : V} : z ∈ Vt 4 ↔ ∃ x : ZF.{4}, z = e4 x :=
  ZF.mem_univSet

/-- Each `Vt l` (`l ≤ 4`) is closed under all set constructors. -/
theorem Vt_level : ∀ l, Level (Vt l)
  | 0 => level_of_embed he0 (fun _ => mem_Vt0)
  | 1 => level_of_embed he1 (fun _ => mem_Vt1)
  | 2 => level_of_embed he2 (fun _ => mem_Vt2)
  | 3 => level_of_embed he3 (fun _ => mem_Vt3)
  | _ + 4 => level_of_embed he4 (fun _ => mem_Vt4)

/-- `Vt l ∈ Vt (l + 1)` for `l < 4` (so `U_l : U_{l + 1}`). -/
theorem Vt_mem_succ : ∀ {l}, l < 4 → Vt l ∈ Vt (l + 1)
  | 0, _ => mem_Vt1.2 ⟨ZF.univSet.{0}, rfl⟩
  | 1, _ => mem_Vt2.2 ⟨ZF.univSet.{1}, rfl⟩
  | 2, _ => mem_Vt3.2 ⟨ZF.univSet.{2}, rfl⟩
  | 3, _ => mem_Vt4.2 ⟨ZF.univSet.{3}, rfl⟩

/-- `Vt l ⊆ Vt (l + 1)` for all `l` (cumulativity). -/
theorem Vt_mono {l : Nat} {z : V} (hz : z ∈ Vt l) : z ∈ Vt (l + 1) := by
  match l with
  | 0 => exact (Vt_level 1).trans_mem hz (Vt_mem_succ (by decide))
  | 1 => exact (Vt_level 2).trans_mem hz (Vt_mem_succ (by decide))
  | 2 => exact (Vt_level 3).trans_mem hz (Vt_mem_succ (by decide))
  | 3 => exact (Vt_level 4).trans_mem hz (Vt_mem_succ (by decide))
  | _ + 4 => exact hz

theorem Vt_le {l l' : Nat} (hle : l ≤ l') {z : V} (hz : z ∈ Vt l) : z ∈ Vt l' := by
  induction hle with
  | refl => exact hz
  | step _ ih => exact Vt_mono ih

end LyrenSoundness.SetModel
