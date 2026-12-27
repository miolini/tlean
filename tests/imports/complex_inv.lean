import Mathlib.Analysis.Complex.Basic

noncomputable section

lemma invNorm (z : ℂ) (h : ‖z‖ = 1) : starRingEnd ℂ z = z⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp
