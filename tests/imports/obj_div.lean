import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section

variable {L : Type*} [Field L] [Algebra ℚ L]

theorem keep (A : IntermediateField ℚ L) [alt : DivisionRing A] :
    (inferInstance : Ring A) = @DivisionRing.toRing A alt := by rfl
