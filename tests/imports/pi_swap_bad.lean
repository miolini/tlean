import Mathlib.Algebra.Group.Prod

theorem third (n : Nat) : ∀ x : Nat × Nat × Nat, x.2.2 = n → x.1 = n := by
  rintro ⟨u, e1, e2⟩ h
  exact h
