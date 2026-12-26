import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

theorem contraMem {G : Type} [Group G] (H K : Subgroup G) (x : G)
    (h : H = K) (hx : x ∈ K) (hn : x ∉ H) : False := by
  exact hn (h ▸ hx)
