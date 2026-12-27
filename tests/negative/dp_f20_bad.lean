theorem shift (f : Nat → Nat → Nat) (n m a b : Nat) (e : a = b)
    (h : f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (m) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n = b) : f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n) n = a := by
  rw [e]
  exact h
