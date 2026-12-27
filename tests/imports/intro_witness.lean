import Mathlib.Data.Set.Insert

theorem fromWitness (p : Nat → Prop) (q : Prop) : (∃ n, p n ∧ q) → q := by
  rintro ⟨n, _, h⟩
  exact h
