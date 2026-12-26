import Mathlib.Data.Nat.Basic

theorem tleanLocalLt (x : Nat) (h : 0 < x * 1) : False := by
  simp at h
