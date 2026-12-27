import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]

theorem invApply (C : Subgroup H) (a : H) (ha : a ∈ C) : a⁻¹ ∈ C := by
  exact C.inv_mem ha
