import Mathlib.Data.Nat.Basic

def allPairs {α : Type} (x y : α) : α × α := (x, y)

theorem firstPair (n : ℕ) : (allPairs n (n + 1)).1 = n := by
  rfl
