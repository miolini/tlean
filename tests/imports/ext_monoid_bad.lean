import Mathlib.GroupTheory.QuotientGroup.Basic

theorem byMembers {G : Type*} [Monoid G] (H K : Submonoid G)
    (h : ∀ x : G, x ∈ H ↔ x ∈ H) : H = K := by
  ext x
  exact h x
