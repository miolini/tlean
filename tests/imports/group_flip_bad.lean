import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem step (x y : G) : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by group
