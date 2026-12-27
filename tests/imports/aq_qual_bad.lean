import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]

theorem invApply (C : Subgroup H) (a b : H) (ha : b ∈ C) : a⁻¹ ∈ C := by
  apply Subgroup.inv_mem C
  exact ha
