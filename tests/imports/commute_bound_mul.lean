import Mathlib.Tactic.Linarith

theorem leCard (x y : ℕ) (h : 2 * x ≤ y) : x * 2 ≤ y := by
  linarith
