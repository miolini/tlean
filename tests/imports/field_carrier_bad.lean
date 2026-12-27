import Mathlib.FieldTheory.IntermediateField.Basic

def endoCarrier {K L : Type} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) : Prop :=
  ∀ σ : E ≃ₐ[K] E, σ = E
