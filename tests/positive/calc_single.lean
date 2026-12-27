theorem oneLink (a b : Nat) (p : a = b) : a = b := by
  calc a = b := by exact p
