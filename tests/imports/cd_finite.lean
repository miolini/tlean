import Mathlib.GroupTheory.OrderOfElement

variable {G : Type} [Group G] [Finite G]

theorem finiteGroup (H : Subgroup G) : Finite H := inferInstance
