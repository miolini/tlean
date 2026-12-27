import Mathlib.Algebra.Group.Subgroup.Basic

def asSubgroup {G : Type} [Group G] (N : Subgroup G) (x : G) (hx : x ∈ N) : N :=
  (⟨x, hx⟩ : N)
