import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem succBound (a b c d : ℕ) (h : a + 1 = b + c) (hl : c ≤ d) :
    a = b + c - 1 ∧ a ≤ b + d := by
  constructor <;> omega

theorem expandBound (a b c d e : ℕ) (h : a = b) (hl : c = b + d) :
    a ≤ c + e := by omega

theorem branchBound (a b e : ℕ) (he : Even e) : (if Even e then a else b) = a := by
  rw [if_pos he]

theorem branchNegative (a b e : ℕ) (he : ¬ Even e) : (if Even e then a else b) = b := by
  rw [if_neg he]
