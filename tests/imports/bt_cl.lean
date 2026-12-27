import Mathlib.GroupTheory.OrderOfElement

variable {G : Type} [Group G]

theorem unchanged (S : Set G) : (fun T : Set G => Subgroup.closure T = Subgroup.closure S) S := rfl
