import Mathlib.Algebra.Group.Subgroup.Basic

variable {H : Type} [Group H]
theorem reuse (D : Subgroup H) (x : H) (hx : x ∈ D) :
    ∃ D ∈ D, x = D := ⟨x, hx, rfl⟩
