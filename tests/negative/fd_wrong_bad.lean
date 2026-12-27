theorem choose (a b c : Nat) (h : a = b) : a = c := by
  first | (rw [h]; done) | (exact h; done)
