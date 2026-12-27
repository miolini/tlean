import Mathlib.Analysis.Complex.Basic

theorem factor (z : ℂ) (n : Nat) : z * (((1 : ℝ) ^ n)⁻¹ : ℂ) = z := by simp
