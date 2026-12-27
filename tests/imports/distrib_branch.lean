import Mathlib.Data.Set.Insert

theorem select (n : Nat) (h : n = 0 ∨ n = 1) : n = 0 ∨ n = 1 := by
  rcases h with e | e <;> rw [e]
  · left
    rfl
  · right
    rfl
