import Mathlib.Algebra.Group.Subgroup.Basic

theorem toUnit {G : Type} [Group G] (C : Subgroup G) (x y : G)
    (h : x = y) : x ∈ C := by
  simp [h]
