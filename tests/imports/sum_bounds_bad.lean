import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem succBound (a b c d : ℕ) (h : a + 1 = b + c) (hl : d ≤ c) :
    a = b + c - 1 ∧ a ≤ b + d := by
  constructor <;> omega
