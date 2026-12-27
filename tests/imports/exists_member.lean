import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]
theorem inside (D : Subgroup H) (x : H) (h : x ∈ D) : ∃ d ∈ D, d = x :=
  ⟨x, h, rfl⟩
