import Mathlib.Data.Nat.Basic

theorem useAtGoal (m n : ℕ) (h : 0 + m = n) : 0 + n = m := by
  rw [Nat.zero_add] at h ⊢
  exact h
