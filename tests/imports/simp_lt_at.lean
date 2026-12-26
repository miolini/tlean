import Mathlib.Data.Nat.Basic

theorem tleanLocalLt (x : Nat) (h : 0 < x * 0) : False := by
  simp at h
