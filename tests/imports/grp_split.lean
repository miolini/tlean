import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem rightNested (a b c d : G) : a * (b * (c * d)) = (a * b) * (c * d) := by group
