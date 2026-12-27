import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open Classical
variable {L : Type*} [Field L] [Algebra ℚ L]

def applyToElt (A : IntermediateField ℚ L) (a : A) : Nat := (a : L)
