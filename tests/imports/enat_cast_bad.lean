import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem castMismatch (a b : ℕ) (h : (a : ℕ∞) = (b : ℕ∞)) : a = b + 1 := by
  norm_cast at h
  exact h
