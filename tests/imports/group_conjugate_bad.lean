import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem step (x y : G) : y = x * (x * y * x⁻¹) * x := by group
