import Mathlib.FieldTheory.IntermediateField.Basic

noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L]
def roots (A : IntermediateField K L) : Prop := ∀ x : A, (∃ m : ℕ, 0 < m ∧ x ^ m = 1) → x = 1 ∨ x = -1
