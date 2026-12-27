import Mathlib.Tactic.NormNum

theorem cancel (a b : ℕ) (h : a * 27 = b * 27) : b = a :=
  (Nat.eq_of_mul_eq_mul_right (by norm_num) h).symm
