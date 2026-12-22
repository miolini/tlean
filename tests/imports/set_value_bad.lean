import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem small (n : ℕ) : 2 ≤ max 1 n := by
  set K := max 1 n with hK
  have h : 2 ≤ K := le_max_left _ _
  clear_value K
  exact h
