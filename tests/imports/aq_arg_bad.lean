import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]

theorem invApply (C : Subgroup H) (a b : H) (ha : b ∈ C) : a⁻¹ ∈ C := by
  apply C.inv_mem
  exact ha
