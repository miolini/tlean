import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]

theorem invApply (C : Subgroup H) (a : H) (ha : a ∈ C) : a⁻¹ ∈ C := by
  apply Subgroup.inv_mem C
  exact ha
