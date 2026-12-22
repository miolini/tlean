import Mathlib.Data.Nat.Basic
theorem chooseBranch (p : Prop) [Decidable p] (a b : Nat)
    (h : p → a = b) : (if p then a else b) = b := by
  split_ifs with hp
  · exact h hp
  · exact hp
