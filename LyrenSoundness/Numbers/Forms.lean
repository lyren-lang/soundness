/-!
# Normal forms of numbers

Chapter 12 of Lyren's specification compares natural numbers by a normal form: a sum of
products, each with a numeral that counts it. This file has the normal form, and the
comparisons of the kernel (`arithmetic.lyr`) as functions on it, with proofs that they
say something true about the values.

The kernel compares factors by conversion. Here that is any test `conv`, and the only
thing asked of it is that two factors which pass it have one value (`Respects`).
-/

namespace LyrenSoundness

/-- A term of type `nat`. An atom is any term that is no numeral, sum or product. -/
inductive Num (α : Type) where
  | lit  (n : Nat)
  | atom (a : α)
  | add  (x y : Num α)
  | mul  (x y : Num α)

/-- A product of factors. The empty one is 1. -/
abbrev Product (α : Type) := List α

/-- Products with their coefficients. The numeral of a sum counts the empty product. -/
abbrev Sum (α : Type) := List (Product α × Nat)

variable {α : Type}

namespace Num

def value (ρ : α → Nat) : Num α → Nat
  | lit n   => n
  | atom a  => ρ a
  | add x y => x.value ρ + y.value ρ
  | mul x y => x.value ρ * y.value ρ

end Num

def Product.value (ρ : α → Nat) : Product α → Nat
  | []     => 1
  | a :: p => ρ a * Product.value ρ p

def Sum.value (ρ : α → Nat) : Sum α → Nat
  | []          => 0
  | (p, n) :: s => n * Product.value ρ p + Sum.value ρ s

/-- Two factors that pass the test have one value. -/
def Respects (conv : α → α → Bool) (ρ : α → Nat) : Prop :=
  ∀ a b, conv a b = true → ρ a = ρ b

/-! ## Products -/

/-- `without_factor`: a product without one factor that converts to `a`. -/
def withoutFactor (conv : α → α → Bool) (a : α) : Product α → Option (Product α)
  | []     => none
  | b :: p => if conv a b then some p else (withoutFactor conv a p).map (b :: ·)

/-- `same_product`: each factor of the one has one of its own in the other. -/
def sameProduct (conv : α → α → Bool) : Product α → Product α → Bool
  | [],     []     => true
  | [],     _ :: _ => false
  | a :: p, q      => match withoutFactor conv a q with
    | none   => false
    | some r => sameProduct conv p r

theorem Product.value_append (ρ : α → Nat) (p q : Product α) :
    Product.value ρ (p ++ q) = Product.value ρ p * Product.value ρ q := by
  induction p with
  | nil => simp [Product.value]
  | cons a p ih => simp [Product.value, ih, Nat.mul_assoc]

theorem withoutFactor_value {conv : α → α → Bool} {ρ : α → Nat} (hc : Respects conv ρ)
    {a : α} {p r : Product α} (h : withoutFactor conv a p = some r) :
    Product.value ρ p = ρ a * Product.value ρ r := by
  induction p generalizing r with
  | nil => simp [withoutFactor] at h
  | cons b p ih =>
    unfold withoutFactor at h
    split at h
    · next hab => cases h; simp [Product.value, hc a b hab]
    · cases hw : withoutFactor conv a p with
      | none => simp [hw] at h
      | some q =>
        simp [hw] at h
        subst h
        simp [Product.value, ih hw, Nat.mul_left_comm]

theorem sameProduct_value {conv : α → α → Bool} {ρ : α → Nat} (hc : Respects conv ρ)
    {p q : Product α} (h : sameProduct conv p q = true) :
    Product.value ρ p = Product.value ρ q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons b q => simp [sameProduct] at h
  | cons a p ih =>
    unfold sameProduct at h
    split at h
    · simp at h
    · next r hr => rw [withoutFactor_value hc hr, Product.value, ih h]

/-! ## Sums and products of sums -/

/-- `joined`: a sum and `n` more times a product. An equal product counts more. -/
def joined (conv : α → α → Bool) (p : Product α) (n : Nat) : Sum α → Sum α
  | []          => [(p, n)]
  | (q, m) :: s =>
    if sameProduct conv p q then (q, m + n) :: s else (q, m) :: joined conv p n s

def plus (conv : α → α → Bool) (x : Sum α) : Sum α → Sum α
  | []          => x
  | (p, n) :: y => plus conv (joined conv p n x) y

/-- One row of a product of two sums, added to `s`. -/
def row (conv : α → α → Bool) (p : Product α) (n : Nat) : Sum α → Sum α → Sum α
  | [],          s => s
  | (q, m) :: y, s => row conv p n y (joined conv (p ++ q) (n * m) s)

def times (conv : α → α → Bool) : Sum α → Sum α → Sum α
  | [],          _ => []
  | (p, n) :: x, y => row conv p n y (times conv x y)

def normal (conv : α → α → Bool) : Num α → Sum α
  | .lit n   => [([], n)]
  | .atom a  => [([a], 1)]
  | .add x y => plus conv (normal conv x) (normal conv y)
  | .mul x y => times conv (normal conv x) (normal conv y)

variable {conv : α → α → Bool} {ρ : α → Nat}

theorem joined_value (hc : Respects conv ρ) (p : Product α) (n : Nat) (s : Sum α) :
    Sum.value ρ (joined conv p n s) = n * Product.value ρ p + Sum.value ρ s := by
  induction s with
  | nil => simp [joined, Sum.value]
  | cons t s ih =>
    obtain ⟨q, m⟩ := t
    unfold joined
    split
    · next h =>
      simp [Sum.value, sameProduct_value hc h, Nat.add_mul]
      omega
    · simp [Sum.value, ih]
      omega

theorem plus_value (hc : Respects conv ρ) (x y : Sum α) :
    Sum.value ρ (plus conv x y) = Sum.value ρ x + Sum.value ρ y := by
  induction y generalizing x with
  | nil => simp [plus, Sum.value]
  | cons t y ih =>
    obtain ⟨p, n⟩ := t
    simp [plus, ih, joined_value hc, Sum.value]
    omega

theorem row_value (hc : Respects conv ρ) (p : Product α) (n : Nat) (y s : Sum α) :
    Sum.value ρ (row conv p n y s)
      = n * Product.value ρ p * Sum.value ρ y + Sum.value ρ s := by
  induction y generalizing s with
  | nil => simp [row, Sum.value]
  | cons t y ih =>
    obtain ⟨q, m⟩ := t
    have move : n * m * (Product.value ρ p * Product.value ρ q)
        = n * Product.value ρ p * (m * Product.value ρ q) :=
      Nat.mul_mul_mul_comm ..
    simp only [row, ih, joined_value hc, Sum.value, Product.value_append, move, Nat.mul_add]
    omega

theorem times_value (hc : Respects conv ρ) (x y : Sum α) :
    Sum.value ρ (times conv x y) = Sum.value ρ x * Sum.value ρ y := by
  induction x with
  | nil => simp [times, Sum.value]
  | cons t x ih =>
    obtain ⟨p, n⟩ := t
    simp [times, row_value hc, ih, Sum.value, Nat.add_mul]

/-- Normalizing changes no value. -/
theorem normal_value (hc : Respects conv ρ) (x : Num α) :
    Sum.value ρ (normal conv x) = x.value ρ := by
  induction x with
  | lit n => simp [normal, Sum.value, Product.value, Num.value]
  | atom a => simp [normal, Sum.value, Product.value, Num.value]
  | add x y hx hy => simp [normal, plus_value hc, hx, hy, Num.value]
  | mul x y hx hy => simp [normal, times_value hc, hx, hy, Num.value]

/-! ## Comparing two sums -/

/-- `without`: a sum without the place of a product that counts there at least `n`
times. The kernel drops the whole place, so what is left can only be smaller. -/
def without (conv : α → α → Bool) (p : Product α) (n : Nat) : Sum α → Option (Sum α)
  | []          => none
  | (q, m) :: s =>
    if n ≤ m ∧ sameProduct conv p q = true then some s
    else (without conv p n s).map ((q, m) :: ·)

/-- `consumes`: each product of `x` has a place of its own in `y`, where it counts at
least as often. -/
def consumes (conv : α → α → Bool) : Sum α → Sum α → Bool
  | [],          _ => true
  | (p, n) :: x, y => match n with
    | 0     => consumes conv x y
    | n + 1 => match without conv p (n + 1) y with
      | none   => false
      | some r => consumes conv x r

theorem without_value (hc : Respects conv ρ) {p : Product α} {n : Nat} {s r : Sum α}
    (h : without conv p n s = some r) :
    n * Product.value ρ p + Sum.value ρ r ≤ Sum.value ρ s := by
  induction s generalizing r with
  | nil => simp [without] at h
  | cons t s ih =>
    obtain ⟨q, m⟩ := t
    unfold without at h
    split at h
    · next hs =>
      cases h
      have := Nat.mul_le_mul_right (Product.value ρ q) hs.1
      simp only [Sum.value, sameProduct_value hc hs.2]
      omega
    · cases hw : without conv p n s with
      | none => simp [hw] at h
      | some u =>
        simp [hw] at h
        subst h
        have := ih hw
        simp only [Sum.value]
        omega

/-- Counting proves an order for all values of the factors. -/
theorem consumes_le (hc : Respects conv ρ) {x y : Sum α} (h : consumes conv x y = true) :
    Sum.value ρ x ≤ Sum.value ρ y := by
  induction x generalizing y with
  | nil => simp [Sum.value]
  | cons t x ih =>
    obtain ⟨p, n⟩ := t
    cases n with
    | zero => simp only [consumes] at h; simpa [Sum.value] using ih h
    | succ n =>
      simp only [consumes] at h
      split at h
      · simp at h
      · next r hr =>
        have := without_value hc hr
        have := ih h
        simp only [Sum.value]
        omega

/-- `at_most` on terms. -/
def atMost (conv : α → α → Bool) (x y : Num α) : Bool :=
  consumes conv (normal conv x) (normal conv y)

/-- `same_number` on terms, as the kernel has it without an index: both directions. -/
def sameNumber (conv : α → α → Bool) (x y : Num α) : Bool :=
  atMost conv x y && atMost conv y x

theorem atMost_le (hc : Respects conv ρ) {x y : Num α} (h : atMost conv x y = true) :
    x.value ρ ≤ y.value ρ := by
  have := consumes_le hc h
  rwa [normal_value hc, normal_value hc] at this

/-- Two numbers that convert have one value. -/
theorem sameNumber_eq (hc : Respects conv ρ) {x y : Num α}
    (h : sameNumber conv x y = true) : x.value ρ = y.value ρ := by
  simp only [sameNumber, Bool.and_eq_true] at h
  exact Nat.le_antisymm (atMost_le hc h.1) (atMost_le hc h.2)

end LyrenSoundness
