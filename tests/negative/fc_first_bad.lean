def hiddenUnit : Nat := 1

theorem reduceAfter (a : Nat) (h : a = hiddenUnit) : a = 1 := by
  rw [h]
  first | exact h | assumption
