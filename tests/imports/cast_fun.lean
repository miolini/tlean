import Mathlib.Analysis.Complex.Basic

theorem factor (z : ℂ) (n : Nat) : z * Complex.ofReal (((1 : ℝ) ^ n)⁻¹) = z := by simp
