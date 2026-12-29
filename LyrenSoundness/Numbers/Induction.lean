import LyrenSoundness.Numbers.Forms

/-!
# Induction over numbers

`elim p z s` on a number takes one step for each unit of the numeral at the end of its
normal form, and waits at what is left (record 71). So `elim p z s (n + 2)` takes two
steps, and `elim p z s (m + n)` none. The values of `elim` are those of `Nat.rec`.
-/

namespace LyrenSoundness

variable {α : Type}

/-- `split`: a sum without its numerals, and what they add up to. -/
def split : Sum α → Sum α × Nat
  | []              => ([], 0)
  | ([], n) :: s    => ((split s).1, n + (split s).2)
  | (a :: p, n) :: s => ((a :: p, n) :: (split s).1, (split s).2)

theorem split_value (ρ : α → Nat) (s : Sum α) :
    Sum.value ρ s = Sum.value ρ (split s).1 + (split s).2 := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨p, n⟩ := t
    cases p <;> simp only [split, Sum.value, Product.value, ih] <;> omega

/-- `climb`: `k` steps from the value at `at_`. -/
def climb {P : Nat → Type u} (s : ∀ n, P n → P (n + 1)) :
    (k at_ : Nat) → P at_ → P (at_ + k)
  | 0,     _,   v => v
  | k + 1, at_, v => (by omega : at_ + 1 + k = at_ + (k + 1)) ▸ climb s k (at_ + 1) (s at_ v)

theorem same_family {P : Nat → Type u} (f : ∀ n, P n) {a b : Nat} (h : a = b) :
    h ▸ f a = f b := by
  cases h
  rfl

/-- The steps from what is left give the induction at the whole number. -/
theorem climb_eq {P : Nat → Type u} (z : P 0) (s : ∀ n, P n → P (n + 1)) (k at_ : Nat) :
    climb s k at_ (Nat.rec z s at_) = Nat.rec z s (at_ + k) := by
  induction k generalizing at_ with
  | zero => rfl
  | succ k ih =>
    unfold climb
    rw [show s at_ (Nat.rec z s at_) = Nat.rec (motive := P) z s (at_ + 1) from rfl, ih]
    exact same_family (fun n => Nat.rec (motive := P) z s n) _

/-- `recur` changes no value: the kernel may replace an induction at a sum by the steps
for its numeral, from the induction at the rest. -/
theorem recur_value {P : Nat → Type u} (z : P 0) (s : ∀ n, P n → P (n + 1))
    (ρ : α → Nat) (x : Sum α) :
    climb s (split x).2 (Sum.value ρ (split x).1) (Nat.rec z s (Sum.value ρ (split x).1))
      = split_value ρ x ▸ (Nat.rec z s (Sum.value ρ x) : P (Sum.value ρ x)) := by
  rw [climb_eq]
  exact (same_family (fun n => Nat.rec (motive := P) z s n) _).symm

end LyrenSoundness
