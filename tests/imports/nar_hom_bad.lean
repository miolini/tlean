import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def hold (A : IntermediateField K L) (f : A →+* L) : L →+* A := f
