import Mathlib.Algebra.Group.Subgroup.Basic

theorem tleanSubgroupClosure {G : Type} [Group G] (D : Subgroup G) (x y : D) :
    (x : G)⁻¹ * (y : G) ∈ D := by
  exact D.mul_mem (D.inv_mem x.2) y.2
