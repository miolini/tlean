import Mathlib.Data.Set.Insert

theorem together (a b : Nat) (h : a = b ∨ a = b) : a = b := by
  rcases h with e | e <;> rw [e]
