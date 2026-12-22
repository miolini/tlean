import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem witness (k : ℤ) : (2 : ℤ) ∣ 2 * k := ⟨k, rfl⟩

theorem oddPred (a : ℤ) (ha : Odd a) : (2 : ℤ) ∣ a - 1 := by
  obtain ⟨k, rfl⟩ := ha
  exact ⟨k, by ring⟩

theorem oddNotDivisible (a : ℤ) (ha : Odd a) : ¬ (2 : ℤ) ∣ a := by
  rw [← even_iff_two_dvd]
  exact Int.not_even_iff_odd.mpr ha

theorem cancelTerm (k : ℤ) : 2 * k + 1 - 1 = 2 * k := by ring
