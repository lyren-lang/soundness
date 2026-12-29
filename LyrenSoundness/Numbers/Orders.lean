import LyrenSoundness.Numbers.Forms

/-!
# Proofs of orders

The rules of "Proofs of orders" in chapter 12, as derivations. `Γ` holds the orders that
are assumed. The records of the kernel are named at each rule.
-/

namespace LyrenSoundness

variable {α : Type}

/-- The type `x ≤ y` (record 70). -/
structure Order (α : Type) where
  low  : Num α
  high : Num α

def Order.Holds (ρ : α → Nat) (o : Order α) : Prop :=
  o.low.value ρ ≤ o.high.value ρ

/-- `Proves conv Γ x y`: there is a proof of `x ≤ y` from the orders of `Γ`. -/
inductive Proves (conv : α → α → Bool) (Γ : List (Order α)) : Num α → Num α → Prop
  /-- An input whose type is an order. -/
  | given {o : Order α} : o ∈ Γ → Proves conv Γ o.low o.high
  /-- `refl` (72 without a proof): the order holds by counting. -/
  | count {x y : Num α} : atMost conv x y = true → Proves conv Γ x y
  /-- An order that follows from the proof of another one (72). -/
  | bound {p q x y : Num α} :
    Proves conv Γ p q → atMost conv (.add x q) (.add y p) = true → Proves conv Γ x y
  /-- `h + k` (73). -/
  | joint {a b c d : Num α} :
    Proves conv Γ a b → Proves conv Γ c d → Proves conv Γ (.add a c) (.add b d)
  /-- `h * k` (74). -/
  | area {a b c d : Num α} : Proves conv Γ a b → Proves conv Γ c d →
    Proves conv Γ (.add (.mul a d) (.mul b c)) (.add (.mul a c) (.mul b d))
  /-- `n * h` (74), where the number stands for a proof of `0 ≤ n`. -/
  | scaled {a b : Num α} (n : Num α) :
    Proves conv Γ a b → Proves conv Γ (.mul n a) (.mul n b)

/-- `refuted` (75): `x` has all products of `y + 1` at least as often. -/
def refuted (conv : α → α → Bool) (x y : Num α) : Bool :=
  atMost conv (.add y (.lit 1)) x

variable {conv : α → α → Bool} {ρ : α → Nat}

/-- `b - a` times `d - c` is not negative. -/
theorem area_le {a b c d : Nat} (h : a ≤ b) (k : c ≤ d) :
    a * d + b * c ≤ a * c + b * d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le k
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- Each proof of an order is right for all values that make the assumed ones true. -/
theorem Proves.sound (hc : Respects conv ρ) {Γ : List (Order α)}
    (hΓ : ∀ o ∈ Γ, o.Holds ρ) {x y : Num α} (h : Proves conv Γ x y) :
    x.value ρ ≤ y.value ρ := by
  induction h with
  | given ho => exact hΓ _ ho
  | count h => exact atMost_le hc h
  | bound _ h ih =>
    have := atMost_le hc h
    simp only [Num.value] at this
    omega
  | joint _ _ ih ik => simp only [Num.value]; omega
  | area _ _ ih ik => exact area_le ih ik
  | scaled n _ ih => exact Nat.mul_le_mul_left _ ih

/-- No number satisfies an order that the kernel refutes. -/
theorem refuted_sound (hc : Respects conv ρ) {x y : Num α}
    (h : refuted conv x y = true) : ¬ x.value ρ ≤ y.value ρ := by
  have := atMost_le hc h
  simp only [Num.value] at this
  omega

/-- A refuted order has no proof from orders that can hold together. -/
theorem no_refuted_proof (hc : Respects conv ρ) {Γ : List (Order α)}
    (hΓ : ∀ o ∈ Γ, o.Holds ρ) {x y : Num α} (h : refuted conv x y = true) :
    ¬ Proves conv Γ x y :=
  fun p => refuted_sound hc h (p.sound hc hΓ)

/-- Without assumptions nothing proves `1 ≤ 0`, the empty type of Lyren. -/
theorem no_proof_of_empty (hc : Respects conv ρ) : ¬ Proves conv [] (.lit 1) (.lit 0) :=
  fun p => absurd (p.sound hc (by simp)) (by simp [Num.value])

end LyrenSoundness
