theorem byBounds (a b c d : Nat) (p : a ≤ b) (q : b = c) (r : c ≤ d) : a ≤ d := by
  calc a ≤ b := by exact p
    _ = c := by exact q
    _ ≤ d := by exact r
