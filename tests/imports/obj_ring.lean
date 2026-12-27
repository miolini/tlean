import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section

variable {L : Type*} [Field L] [Algebra ℚ L]

abbrev ringOn (A : IntermediateField ℚ L) : Ring A := inferInstance
