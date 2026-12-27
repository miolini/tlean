import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section

variable {L : Type*} [Field L] [Algebra ℚ L]

abbrev ringOn (A : IntermediateField ℚ L) : Ring A := inferInstance

abbrev changeRing (A B : IntermediateField ℚ L) : Ring B := ringOn A
