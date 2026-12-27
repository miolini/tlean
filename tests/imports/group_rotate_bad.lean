import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem step (x y z : G) : x * y * (z * x) = (x * (z * y)) * x := by group
