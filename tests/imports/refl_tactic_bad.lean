theorem localEq (a b : Nat) : a = b := by
  have h : a = b := rfl
  exact h
