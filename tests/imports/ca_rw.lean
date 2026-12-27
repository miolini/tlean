import Mathlib.Tactic.NormNum

theorem cancelPow (x n : ℕ) (h : 2 ^ (n + 1) = x * 2) : x = 2 ^ n := by
  rw [pow_succ] at h
  exact (Nat.eq_of_mul_eq_mul_right (by norm_num) h).symm
