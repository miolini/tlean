import Mathlib.Algebra.Group.Int.Units
import Mathlib.GroupTheory.QuotientGroup.Basic

theorem closeUnits {G : Type} [Group G] :
    ((1, -1, 1) : G × ℤˣ × ℤˣ) * (1, -1, 1) = 1 := by simp
