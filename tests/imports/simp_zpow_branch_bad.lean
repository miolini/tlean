import Mathlib.GroupTheory.OrderOfElement

theorem subgroupTwo {G : Type*} [Group G] (g y : G) (ord : orderOf g = 2)
    (h : y ∈ Subgroup.zpowers g) : y = 1 ∨ y = g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [← zpow_mod_orderOf, ord]
  rcases Int.emod_two_eq_zero_or_one k with hk | hk
  · right; simp [hk]
  · right; simp [hk]
