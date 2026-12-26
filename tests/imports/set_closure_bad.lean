import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
open Subgroup
variable {G : Type} [Group G]
theorem inClosure (x y z : G) : zpowers z ≤ Subgroup.closure {x,y} := by
  set H := Subgroup.closure {x,y} with hH
  have hZ : zpowers y ≤ H := Subgroup.zpowers_le.2 (Subgroup.subset_closure (by simp))
  exact hZ
