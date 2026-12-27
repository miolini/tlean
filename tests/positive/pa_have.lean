theorem typedInProof (a b : Nat) (h : a = b) : a = b :=
  (by
    have h' : a = b := h
    exact h')
