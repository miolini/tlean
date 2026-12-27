import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]

theorem invApply (C : Subgroup H) (a : H) (ha : a ∈ C) : a⁻¹ * a ∈ C := by
  apply C.inv_mem
  exact ha
