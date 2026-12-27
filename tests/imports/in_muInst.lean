import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
abbrev unity (A : IntermediateField K L) : One A := inferInstance
