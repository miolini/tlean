import Mathlib.Data.Nat.Basic

theorem tleanSplitPlain (n : Nat) : n = n := by
  rcases n with _ | _ | k
  · rfl
  · rfl
  · rfl
