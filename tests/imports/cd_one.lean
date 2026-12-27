import Mathlib.GroupTheory.OrderOfElement

variable {G : Type} [Group G]

theorem inhabitant (H : Subgroup G) : Nonempty H := inferInstance
