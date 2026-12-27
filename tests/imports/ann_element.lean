import Mathlib.Algebra.Group.Subgroup.Basic

theorem sameElement {G : Type} [Group G] (N : Subgroup G) (x y : G)
    (h : x * y * x⁻¹ ∈ N) : (⟨x * y * x⁻¹, h⟩ : N).1 = x * y * x⁻¹ := by rfl
