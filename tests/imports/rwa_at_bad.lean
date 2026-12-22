import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem secondPower (a : ℤ) (e : ℕ) (h : a ^ e - 1 ^ e = 2) : a ^ e - 1 = 3 := by
  rwa [one_pow] at h
