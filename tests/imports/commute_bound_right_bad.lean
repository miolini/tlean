import Mathlib.Tactic.Linarith

theorem leCard (x y z w : ℕ) (h : y ≤ x * z) : w ≤ z * x := by
  linarith
