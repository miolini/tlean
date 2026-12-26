import Mathlib.GroupTheory.QuotientGroup.Basic

theorem byMembers {G : Type*} [Group G] (H K : Subgroup G)
    (h : ∀ x : G, x ∈ H ↔ x ∈ H) : H = K := by
  ext x
  exact h x
