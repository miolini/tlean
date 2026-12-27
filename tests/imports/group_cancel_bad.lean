import Mathlib.Tactic.Group

variable {G : Type} [Group G]

theorem step (x y : G) : y = y * (y⁻¹ * x) := by group
