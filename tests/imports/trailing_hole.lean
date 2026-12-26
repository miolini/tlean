theorem build (p q : Nat) (h : p = q) (f : p = q → q = p) : q = p := f h

theorem useTerm (n m : Nat) (h : n = m) : m = n := by
  refine build n m h fun hp => ?_
  exact hp.symm
