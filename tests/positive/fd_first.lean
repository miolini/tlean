theorem choose (a b : Nat) (e : a = b) : a = b := by
  first | (rw [e]; done) | (exact e; done)
