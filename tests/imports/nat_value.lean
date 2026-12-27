import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem padicTwo : padicValInt 2 ((5 : ℤ) ^ 2 - 1) = 3 := by
  have h : ((5 : ℤ) ^ 2 - 1) = ((2 ^ 3 * 3 : ℕ) : ℤ) := by norm_num
  rw [h, padicValInt.of_nat, padicValNat.mul (show 2 ^ 3 ≠ 0 by norm_num) (show 3 ≠ 0 by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
