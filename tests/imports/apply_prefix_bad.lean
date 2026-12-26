theorem reversed {α : Type} (x y : α) (h : x = y) : y = x := Eq.symm h

theorem reverseGiven (n m : Nat) (h : m = m) : n = m := by
  apply reversed
  exact h
