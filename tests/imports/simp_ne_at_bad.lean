import Mathlib.Data.Nat.Basic

theorem tleanLocalNe (x : Nat) (h : x * 0 ≠ x) : False := by
  simp at h
