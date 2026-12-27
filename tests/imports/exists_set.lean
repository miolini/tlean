import Mathlib.Data.Set.Basic

universe u

theorem point {α : Type u} (A : Set α) (x : α) (hx : x ∈ A) : ∃ y ∈ A, x = y :=
  ⟨x, hx, rfl⟩
