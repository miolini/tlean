import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem badDivisor (a : ℤ) (ha : Odd a) : (3 : ℤ) ∣ a - 1 := by
  obtain ⟨k, rfl⟩ := ha
  exact ⟨k, by ring⟩
