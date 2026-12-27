import Mathlib.Algebra.Group.Prod

theorem third (n : Nat) : ∀ x : Nat × Nat × Nat, x.1 = n → n = x.1 := by
  rintro ⟨u, e1, e2⟩ h
  exact h.symm
