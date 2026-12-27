import Mathlib.Algebra.Field.Basic
variable {K : Type*} [f : Field K]

theorem currentField : (inferInstance : Field K) = f := rfl
