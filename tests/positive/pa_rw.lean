theorem bracketed (a b c : Nat) (h : a = b) (j : b = c) : a = c :=
  (by rw [h, j])
