import Mathlib.Algebra.Field.Basic
variable {K : Type*} [f : Field K]

theorem currentField : (inferInstance.{1} : Field K) = f := rfl
