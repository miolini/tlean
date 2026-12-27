import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem step (x y z : G) : x * y * (z * x) = (x * (y * z)) * x := by group
