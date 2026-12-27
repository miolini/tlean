import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open Classical
variable {L : Type*} [Field L] [Algebra ℚ L]

theorem keepLocal (A : IntermediateField ℚ L) (early : Field A) [alt : Field A] :
    (inferInstance : Field A) = early := rfl
