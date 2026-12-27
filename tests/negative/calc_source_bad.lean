theorem chain (a b c d : Nat) (p : a = b) (q : b = c) (r : c = d) : a = d := by
  calc b = b := rfl
       _ = c := by exact q
       _ = d := r
