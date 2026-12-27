import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
abbrev ofOne (A : IntermediateField K L) : OfNat A 1 := inferInstance
