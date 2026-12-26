import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
theorem refineCyclic {G : Type} [Group G] [Finite G] (x : G) (n : ℕ)
    (ho : orderOf x = n) (hc : Nat.card G = n) (h : 0 < n) :
    IsCyclic G ∧ Nat.card G = n ∧ orderOf x = n ∧ 0 < n := by
  refine ⟨isCyclic_of_orderOf_eq_card _ (ho.trans hc.symm), hc, ho, ?_⟩
  exact hc
