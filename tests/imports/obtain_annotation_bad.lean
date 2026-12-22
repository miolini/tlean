import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem elim (K : ℕ) (h : ∃ n, K = n + 1) : K = K := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := h
  rfl
