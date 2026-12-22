import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem secondPower (a : ℤ) (e : ℕ) (h : a ^ e - 1 ^ e = 2) : a ^ e - 1 = 2 := by
  rw [one_pow] at h
  exact h
