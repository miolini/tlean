import Mathlib.Data.Set.Basic

theorem binding (x y : Nat) (f : Nat → Set Nat) (h : y ∈ f x) :
    ∃ x ∈ f x, x = y := ⟨y, h, rfl⟩
