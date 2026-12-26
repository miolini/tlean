import Mathlib.Tactic.Linarith

theorem leCard (x y w : ℕ) (h : 2 * x ≤ y) : x * 2 ≤ w := by
  linarith
