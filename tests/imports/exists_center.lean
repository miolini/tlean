import Mathlib.GroupTheory.Subgroup.Center

theorem central {H : Type} [Group H] (D : Subgroup H) (x : H) (hx : x ∈ D)
    (z : H) (hz : z ∈ Subgroup.center H) :
    ∃ a ∈ D, ∃ b ∈ Subgroup.center H, x * z = a * b := by
  refine ⟨x, hx, z, hz, ?_⟩
  rfl
