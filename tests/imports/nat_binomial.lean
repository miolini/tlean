import Mathlib.Tactic.Ring

theorem binomialShift (m x : ℕ) : (1 + 2 * x * m)^2 = 1 + 4 * x * (m + x * m ^ 2) := by
  ring
