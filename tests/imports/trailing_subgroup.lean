import Mathlib.GroupTheory.QuotientGroup.Basic

theorem allMembers {G : Type} [Group G] (H : Subgroup G)
    (h : ∀ g : G, g ∈ H) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  exact h g
