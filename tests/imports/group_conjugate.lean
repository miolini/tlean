import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem step (x y : G) : y = x⁻¹ * (x * y * x⁻¹) * x := by group
