import Mathlib.GroupTheory.OrderOfElement

variable {G : Type} [Group G]

theorem changed (S T : Set G) : (fun U : Set G => Subgroup.closure U = Subgroup.closure S) T := rfl
