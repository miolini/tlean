import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem t (K : ℕ) (h : 1 ≤ K) : 2 ≤ K := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  exact h
