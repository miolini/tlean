import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem maxA (n : ℕ) : 1 ≤ max 1 n := le_max_left _ _
theorem maxB (n : ℕ) : n ≤ max 1 n := le_max_right _ _
