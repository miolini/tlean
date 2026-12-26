import Mathlib.Tactic.Linarith

theorem leCard (x y z : ℕ) (h : x + z ≤ y) : z + x ≤ y := by
  linarith
