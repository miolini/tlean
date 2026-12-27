import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section

variable {L : Type*} [Field L] [Algebra ℚ L]

abbrev commOn (A : IntermediateField ℚ L) : CommRing A := inferInstance

abbrev changeComm (A B : IntermediateField ℚ L) : CommRing B := commOn A
