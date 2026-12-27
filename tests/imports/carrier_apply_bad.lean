import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open Classical
variable {L : Type*} [Field L] [Algebra ℚ L]

def applyToElt (A : IntermediateField ℚ L) (σ : A ≃ₐ[ℚ] A) (a : A) : Nat := σ a
