import Mathlib.NumberTheory.Padics.PadicVal.Basic
theorem evenPower (j : ℕ) (hj : 0 ≤ j) : Even (2 ^ j) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
