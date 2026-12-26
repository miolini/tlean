import Mathlib.Algebra.Group.Subgroup.Basic

def tleanAsSubgroup {G : Type} [Group G] (D : Subgroup G) : Subgroup G := D

theorem tleanInvMember {G : Type} [Group G] (D E : Subgroup G) (x : tleanAsSubgroup D) :
    (x : G)⁻¹ ∈ E := by exact (tleanAsSubgroup D).inv_mem x.2
