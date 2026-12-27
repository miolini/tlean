import Mathlib.Analysis.Complex.Basic

noncomputable section

lemma complex_conj {z : ℂ} {m : ℕ} (hm : m ≠ 0) (hz : z ^ m = 1) :
    starRingEnd ℂ z = z⁻¹ := by
  have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hm
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
  simp
