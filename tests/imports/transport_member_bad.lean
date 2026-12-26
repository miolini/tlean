import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

theorem contraMem {G : Type} [Group G] (H K L : Subgroup G) (x : G)
    (h : H = K) (hx : x ∈ L) (hn : x ∉ H) : False := by
  exact hn (h ▸ hx)
