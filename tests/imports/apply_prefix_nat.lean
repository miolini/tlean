theorem reversedNat (x y : Nat) (h : x = y) : y = x := Eq.symm h

theorem reverseGiven (n m : Nat) (h : m = n) : n = m := by
  apply reversedNat
  exact h
