import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (A : IntermediateField K L)

def valOn {E : Type*} [Field E] [Algebra K E] (f : E ≃ₐ[K] E) (x : E) : E := f x

def valInside (f : A ≃ₐ[K] A) (x : L) : A := valOn f x
