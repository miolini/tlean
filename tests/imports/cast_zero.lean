import Mathlib
lemma castZero (N m : ℕ) (a : ℤ) : ((a : ZMod (2 ^ N)) ^ m = 1) ↔ (((a ^ m - 1 : ℤ)) : ZMod (2 ^ N)) = 0 := by
  push_cast; exact sub_eq_zero.symm
