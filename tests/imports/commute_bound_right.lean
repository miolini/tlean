import Mathlib.Tactic.Linarith

theorem leCard (x y z : ℕ) (h : y ≤ x * z) : y ≤ z * x := by
  linarith
