import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem castEqual (a b : ℕ) (h : (a : ℕ∞) = (b : ℕ∞)) : b = a := by
  norm_cast at h
  exact h.symm

theorem castSum (a b : ℕ) : a + b = b + a := by
  have h := ENat.natCast_add a b
  norm_cast at h
  omega
