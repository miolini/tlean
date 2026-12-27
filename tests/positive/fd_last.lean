theorem choose (a b : Nat) (e : a = b) : a = b := by
  first | (rfl; done) | (exact e; done)
