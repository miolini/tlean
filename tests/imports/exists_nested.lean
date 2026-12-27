import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]
theorem split (D E : Subgroup H) (x y : H) (hx : x ∈ D) (hy : y ∈ E) :
    ∃ d ∈ D, ∃ z ∈ E, x * y = d * z := by
  exact ⟨x, hx, y, hy, rfl⟩
