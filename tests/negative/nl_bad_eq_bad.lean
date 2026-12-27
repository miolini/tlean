theorem byBounds (a b c : Nat) (p : a ≤ b) (q : c = b) : a ≤ c := by
  calc a ≤ b := p
    _ = c := q
