theorem transport (n m : Nat) (h : n = m) : (fun k : Nat => k = m) n := h
