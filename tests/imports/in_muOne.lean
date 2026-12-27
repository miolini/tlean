import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
def unitValue (A : IntermediateField K L) : A := 1
