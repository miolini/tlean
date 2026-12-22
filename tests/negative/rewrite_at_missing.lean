theorem noSite (a b c d : Nat) (hab : a = b) (h : c = d) : c = d := by
  rw [hab] at h
  exact h
