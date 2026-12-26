import Mathlib.Tactic.Linarith

theorem leCard (x y z w : ℕ) (h : x + z ≤ y) : z + x ≤ w := by
  linarith
