import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section

variable {L : Type*} [Field L] [Algebra ℚ L]

theorem keep (A : IntermediateField ℚ L) (earlier : Ring A) [alt : Ring A] :
    (inferInstance : Ring A) = earlier := by rfl
