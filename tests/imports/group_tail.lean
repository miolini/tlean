import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem step (x y : G) : x * y = x * y * x⁻¹ * x := by group
