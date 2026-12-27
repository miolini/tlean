import Mathlib.Tactic.Group
variable {G : Type} [Group G]

theorem viaProduct (a b c : G) :
    a * b * c = a * (b * c) := by
  calc a * b * c = a * b * c := by rfl
       _ = a * (b * c) := by group
