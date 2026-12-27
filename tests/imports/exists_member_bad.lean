import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]
theorem inside (D : Subgroup H) (x : H) (h : x ∈ D) : ∃ d ∈ D, d = 1 :=
  ⟨x, h, rfl⟩
