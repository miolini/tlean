import Mathlib.GroupTheory.OrderOfElement

theorem expone {G : Type*} [Group G] (g : G) (k : ℤ) (hk : k = 0) :
    g ^ k = g := by simp [hk]
