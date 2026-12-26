import Mathlib.Data.Nat.ModEq

theorem hasTail (n : ℕ) (h : 1 ≤ n) : ∃ k, n = k + 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact ⟨k, rfl⟩
