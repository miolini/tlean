import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (A : IntermediateField K L)

abbrev baseStructure : Algebra K A := (inferInstance : Algebra K L)
