import Mathlib.Data.Nat.Basic

theorem useAtGoal (m n : ℕ) (h : 0 + m = n) : 0 + m = n := by
  rw [Nat.zero_add] at h ⊢
  exact h
