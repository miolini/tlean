import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev parent (A : IntermediateField K L) [_s : NonAssocCommSemiring A] : NonAssocSemiring A := inferInstance
theorem sameParent (A : IntermediateField K L) [s : NonAssocCommSemiring A] : @parent K L _ _ _ A s = @NonAssocCommSemiring.toNonAssocSemiring A s := by rfl
