import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem leftNested (a b c : G) : (a * b) * c = b * (a * c) := by group
