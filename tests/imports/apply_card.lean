import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

variable {G : Type} [Group G] [Finite G]
lemma fullSubgroup (H : Subgroup G) (h : Nat.card H = Nat.card G) : H = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  exact h
