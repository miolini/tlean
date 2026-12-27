import Mathlib.Algebra.Group.Subgroup.Basic

def asSubgroup {G : Type} [Group G] (N : Subgroup G) (x y : G) (hx : x ∈ N) : N :=
  (⟨y, hx⟩ : N)
