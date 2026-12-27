import Mathlib.Tactic.NormNum

theorem cancel (a b : ℕ) (h : a * 2 = b * 3) : b = a :=
  (Nat.eq_of_mul_eq_mul_right (by norm_num) h).symm
