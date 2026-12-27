theorem ordered (a b c : Nat) (e : a = b) (f : b = c) : (a = c) ∧ (a = b) :=
  ⟨(by rw [e, f]), e⟩
