import Mathlib.GroupTheory.QuotientGroup.Basic

theorem splitFactors {G : Type} [Group G] (x y : G) :
    (x, y) = (y, 1) * (1, y) := by
  apply Prod.ext
  · simp
  · simp
