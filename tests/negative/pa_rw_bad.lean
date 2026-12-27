theorem bracketed (a b c d : Nat) (h : a = b) (j : b = c) : a = d :=
  (by rw [h, j])
