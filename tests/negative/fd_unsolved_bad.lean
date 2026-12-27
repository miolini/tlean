theorem choose (a b : Nat) : a = b := by
  first | (rfl; done) | (done)
