import Mathlib.GroupTheory.QuotientGroup.Basic

theorem productRight {G H : Type} [Group G] [Group H] (x : G) (y : H) :
    (x, 1) * (1, y) = (x, y) := by simp
