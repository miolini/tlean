import Mathlib.Data.Nat.Basic

theorem tleanSplitTwoBad (n : Nat) : n = 0 ∨ ∃ k, n = Nat.succ k := by
  rcases n with _ | k
  · left; rfl
  · right; exact ⟨Nat.succ k, rfl⟩
