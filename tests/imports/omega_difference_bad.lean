import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem posFin (n N V W : ℕ) (h : N + 1 - V ≤ n + 2) (hw : W + 1 = V + (n + 1)) : N ≤ W := by omega
