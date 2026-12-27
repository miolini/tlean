import Mathlib.Tactic.Group

theorem chosen : ∀ {G : Type} [Group G] (x y : G), ∃ z : G, x = y * z := by
  intro G _ x y
  refine ⟨y⁻¹ * x, ?_⟩
  group
