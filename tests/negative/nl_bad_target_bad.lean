theorem byBounds (a b c : Nat) (p : a ≤ b) (q : b = c) : c ≤ a := by
  calc a ≤ b := p
    _ = c := q
