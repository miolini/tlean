import Mathlib.GroupTheory.QuotientGroup.Basic

theorem splitFactors {G : Type} [Group G] (x y : G) :
    (x, y) = (x, 1) * (1, y) := by
  apply Prod.ext
  · simp
  · simp
