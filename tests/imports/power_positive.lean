import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem evenPower (j : ℕ) (hj : 1 ≤ j) : Even (2 ^ j) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
theorem posPower (j : ℕ) : 0 < 2 ^ j := by positivity
