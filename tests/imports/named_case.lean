import Mathlib.GroupTheory.QuotientGroup.Basic

theorem reprQuot {G : Type} [CommGroup G] (N : Subgroup G) (q : G ⧸ N) :
    ∃ g : G, QuotientGroup.mk g = q := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  by_cases h : True
  · exact ⟨g, rfl⟩
  · exact ⟨g, rfl⟩
