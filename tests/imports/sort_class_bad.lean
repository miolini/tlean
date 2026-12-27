import Mathlib.Algebra.Field.Basic
variable {K : Type*} [f : Field K]

theorem currentField (g : Field K) (h : Field K) : (inferInstance : Field K) = g ∧ g = h := ⟨rfl, rfl⟩
