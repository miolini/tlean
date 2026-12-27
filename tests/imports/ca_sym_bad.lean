import Mathlib.Tactic.NormNum

theorem cancel (a b : ℕ) (h : a * 0 = b * 0) : b = a :=
  (Nat.eq_of_mul_eq_mul_right (by norm_num) h).symm
