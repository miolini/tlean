import Mathlib.Tactic.Group

theorem underBinders : ∀ {G : Type} [Group G] (x y : G), x = y * (y⁻¹ * x) := by
  intro G _ x y
  group
