theorem oneLink (a b : Nat) (p : a = b) : a = b := by
  calc b = a := by exact p
