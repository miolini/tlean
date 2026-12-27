import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev parent (A : IntermediateField K L) : NonAssocCommSemiring A := inferInstance
