import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem wrongPower (a : ℤ) (e : ℕ) (h : a ^ e - 1 ^ e = 2) : 1 - (1 : ℤ) = 2 := by
  rw [one_pow] at h
  exact h
