import Mathlib.GroupTheory.OrderOfElement

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem equal (H : Subgroup G) (S : Set G) (h : H ≤ Subgroup.closure S)
    (k : Nat.card (Subgroup.closure S) ≤ Nat.card H) :
    H = Subgroup.closure S := Subgroup.eq_of_le_of_card_ge h k
