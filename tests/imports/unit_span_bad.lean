import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Prod

def tleanUnitSpan : Prop :=
  ∀ a b : ℤˣ,
    Subgroup.closure {((a, 1) : ℤˣ × ℤˣ), ((1, b) : ℤˣ × ℤˣ)} =
      Subgroup.closure {((1, b) : ℤˣ × ℤˣ), ((a, True) : ℤˣ × ℤˣ)}
