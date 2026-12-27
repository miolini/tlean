theorem byBounds (a b c : Nat) (p : a ≤ b) (q : b = c) : a ≤ c := by
  calc a ≤ b := p
    _ = c := missing
