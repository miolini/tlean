theorem chain (a b c d : Nat) (p : a = b) (q : b = c) (r : c = d) : a = d := by
  calc a = b := p
       _ = c := by exact q
       _ = c := rfl
