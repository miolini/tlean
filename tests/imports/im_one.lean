import Mathlib.Algebra.Group.Subgroup.Basic

theorem toUnit {G : Type} [Group G] (C : Subgroup G) (x : G)
    (h : x = 1) : x ∈ C := by
  simp [h]
