import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem negFin (n N V W : ℕ) (h : n + 1 = 1 ∨ n + 1 = N + 1 - V) (hp : 0 ≤ n) (hw : W + 1 = V + n) : ¬ N ≤ W := by omega
