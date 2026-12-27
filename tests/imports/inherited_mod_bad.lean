import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (A : IntermediateField K L)

abbrev modStructure : Module K A := (inferInstance : Module K L)
