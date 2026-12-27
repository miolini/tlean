import Mathlib.Algebra.Group.Subgroup.Basic

theorem toUnit {G : Type} [Group G] (C : Subgroup G) (x y z : G)
    (h : x = y) (j : y = 1) : z ∈ C := by
  simp [h, j]
