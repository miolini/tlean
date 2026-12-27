import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section

variable {L : Type*} [Field L] [Algebra ℚ L]

theorem keep (A : IntermediateField ℚ L) (earlier : CommRing A) [alt : CommRing A] :
    (inferInstance : CommRing A) = earlier := by rfl
