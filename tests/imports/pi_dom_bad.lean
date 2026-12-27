import Mathlib.Algebra.Group.Prod

theorem joinArgs (P : Nat × Nat × Nat → Prop)
    (h : ∀ a b c : Nat, P (a,b,c)) : ∀ x, P x := by
  rintro ⟨a, b, c⟩
  exact h a c b
