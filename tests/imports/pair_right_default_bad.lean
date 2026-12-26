import Mathlib.GroupTheory.QuotientGroup.Basic

theorem productRight {G H : Type} [Group G] [Group H] (x : G) (y z : H) :
    (x, 1) * (1, y) = (x, z) := by simp
