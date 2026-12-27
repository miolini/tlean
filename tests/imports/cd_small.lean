import Mathlib.GroupTheory.OrderOfElement

open Subgroup
variable {G : Type} [Group G] [Finite G]

theorem positive (H : Subgroup G) : 0 < Nat.card H := Nat.card_pos
