def hiddenUnit : Nat := 1

theorem reduceAfter (a : Nat) (h : hiddenUnit = a) : a = 1 := by
  rw [← h]
  first | assumption | rfl
