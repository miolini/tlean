import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
theorem exactOne (A : IntermediateField K L) : (1 : A) = 1 := by rfl
