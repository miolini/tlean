import Mathlib.FieldTheory.IntermediateField.Basic

def sameField {K L : Type} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) : IntermediateField K L := E

def endoField {K L : Type} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) : Prop :=
  ∀ σ : sameField E ≃ₐ[K] sameField E, σ = E
