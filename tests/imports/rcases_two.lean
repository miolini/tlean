import Mathlib.Data.Nat.Basic

theorem tleanSplitTwo (n : Nat) : n = 0 ∨ ∃ k, n = Nat.succ k := by
  rcases n with _ | k
  · left; rfl
  · right; exact ⟨k, rfl⟩
