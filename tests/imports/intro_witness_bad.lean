import Mathlib.Data.Set.Insert

theorem fromWitness (p : Nat → Prop) (q r : Prop) : (∃ n, p n ∧ q) → r := by
  rintro ⟨n, _, h⟩
  exact h
