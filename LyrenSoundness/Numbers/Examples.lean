import LyrenSoundness.Numbers.Orders

/-!
# Examples of chapter 12

They show that the functions decide what the specification says, and not only that they
are sound. A test that always fails would be sound, too.
-/

namespace LyrenSoundness.Examples

abbrev N := Num String

def same (x y : N) : Bool := sameNumber (· == ·) x y

def le (x y : N) : Bool := atMost (· == ·) x y

def m : N := .atom "m"
def n : N := .atom "n"

instance : Add N := ⟨.add⟩
instance : Mul N := ⟨.mul⟩
instance (k : Nat) : OfNat N k := ⟨.lit k⟩

/-- The test of names respects every assignment. -/
theorem names (ρ : String → Nat) : Respects (· == ·) ρ := by
  intro a b h
  rw [eq_of_beq h]

-- `2 * (m + n)` and `n + m + (m + n)` are one number.
example : same (2 * (m + n)) (n + m + (m + n)) = true := by decide
example : same ((m + n) * (m + n)) (m * m + 2 * m * n + n * n) = true := by decide
example : same (m + 0) (1 * m) = true := by decide
example : same (m * n) (m + n) = false := by decide

-- `m ≤ 3 * m + n` holds by counting, and `n ≤ n * n` needs a proof.
example : le m (3 * m + n) = true := by decide
example : le n (n * n) = false := by decide

-- `n < n` has a refutation, and `n ≤ 0` has none, since it holds for 0.
example : refuted (· == ·) (n + 1) n = true := by decide
example : refuted (· == ·) n 0 = false := by decide

-- The faults of `trusted.md`: `5 ≤ 3`, `m * n = m * m` and `P + 3 * P = 2 * P`.
example : le 5 3 = false := by decide
example : same (m * n) (m * m) = false := by decide
example : same (m + 3 * m) (2 * m) = false := by decide

def i : N := .atom "i"
def j : N := .atom "j"
def w : N := .atom "w"
def h : N := .atom "h"

/-- `cell` of chapter 12: with `p : i < h` and `q : j < w`, the term `w * p + q` proves
`i * w + j < h * w`. -/
theorem cell : Proves (· == ·) [⟨i + 1, h⟩, ⟨j + 1, w⟩] (i * w + j + 1) (h * w) :=
  have p : Proves _ _ (i + 1) h := .given (o := ⟨i + 1, h⟩) (by simp)
  have q : Proves _ _ (j + 1) w := .given (o := ⟨j + 1, w⟩) (by simp)
  .bound (.joint (.scaled w p) q) (by decide)

/-- `squares` of chapter 12: with `s : m ≤ n`, the term `s * s` proves
`2 * m * n ≤ m * m + n * n`. -/
theorem squares : Proves (· == ·) [⟨m, n⟩] (2 * m * n) (m * m + n * n) :=
  have s : Proves _ _ m n := .given (o := ⟨m, n⟩) (by simp)
  .bound (.area s s) (by decide)

end LyrenSoundness.Examples
