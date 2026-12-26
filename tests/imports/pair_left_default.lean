import Mathlib.GroupTheory.QuotientGroup.Basic

def productLeft {G H : Type} [Group G] [Group H] (x : G) (y : H) : Prop :=
  (1, y) * (x, 1) = (x, y)
