import Mathlib.GroupTheory.QuotientGroup.Basic

theorem allMembers {G : Type} [Group G] (H K : Subgroup G)
    (h : ∀ g : G, g ∈ K) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  exact h g
