import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.ModEq

theorem branchOrder {G : Type} [Monoid G] (x : ℕ → G)
    (z : orderOf (x 0) = 2 ^ 0)
    (lo : ∀ n : ℕ, ¬ (x (Nat.succ n)) ^ (2 ^ n : ℕ) = 1)
    (hi : ∀ n : ℕ, (x (Nat.succ n)) ^ (2 ^ (n + 1) : ℕ) = 1)
    (extra : ∀ m : ℕ, ∃ t : ℕ, 2 ^ m = t)
    (k : ℕ) : orderOf (x k) = 2 ^ k := by
  cases k with
  | zero => exact z
  | succ n =>
    apply orderOf_eq_prime_pow
    · obtain ⟨t, _ht⟩ := extra n
      have _h : 2 ^ (n + 1) ∣ 2 ^ n * t := by exact dvd_mul_right _ _
      exact lo n
    · exact hi n
