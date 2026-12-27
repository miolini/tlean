import Mathlib.GroupTheory.QuotientGroup.Basic

theorem units {G : Type} [Group G] (x y : G) : x * 1 = x ∧ 1 * y = y := by
  constructor
  · simp
  · simp
