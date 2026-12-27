theorem typedInProof (a b : Nat) (h : a = b) : a = b :=
  (by
    have h' : b = a := h
    exact h')
