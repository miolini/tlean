theorem byBounds (a b c : Nat) (p : b ≤ a) (q : b = c) : a ≤ c := by
  calc a ≤ b := p
    _ = c := q
