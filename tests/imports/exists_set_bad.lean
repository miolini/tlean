import Mathlib.Data.Set.Basic

theorem point (A : Set Nat) (x : Nat) (hx : x ∈ A) : ∃ y ∈ A, False :=
  ⟨x, hx, rfl⟩
