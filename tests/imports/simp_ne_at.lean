import Mathlib.Data.Nat.Basic

theorem tleanLocalNe (x : Nat) (h : x * 1 ≠ x) : False := by
  simp at h
