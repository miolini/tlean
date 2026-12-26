theorem localEq (a : Nat) : a = a := by
  have h : a = a := rfl
  exact h
