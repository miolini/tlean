import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section

variable {L : Type*} [Field L] [Algebra ℚ L]

theorem keep (A : IntermediateField ℚ L) [alt : Field A] :
    (inferInstance : Ring A) = @CommRing.toRing A (@Field.toCommRing A alt) := by rfl
