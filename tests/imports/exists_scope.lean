import Mathlib.Data.Set.Basic

theorem binding (x y : Nat) (f : Nat → Set Nat) (h : y ∈ f y) (_hx : x = x) :
    ∃ x ∈ f x, x = y ∧ y = y := ⟨y, h, rfl, rfl⟩
