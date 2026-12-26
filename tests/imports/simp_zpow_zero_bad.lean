import Mathlib.GroupTheory.OrderOfElement

theorem expzero {G : Type*} [Group G] (g : G) (k : ℤ) (hk : k = 1) :
    g ^ k = 1 := by simp [hk]
