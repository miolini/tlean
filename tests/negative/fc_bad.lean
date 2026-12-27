def hiddenUnit : Nat := 1

theorem reduceAfter (a : Nat) (h : a = hiddenUnit) : a = 2 := by
  rw [h]
  first | rfl | decide
