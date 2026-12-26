import Mathlib.GroupTheory.QuotientGroup.Basic

def productNested {G H : Type} [Group G] [Group H] (x : G) (y : H) : Prop :=
  (1, x, 1) * (y, 1, y) = (y, x, y)
