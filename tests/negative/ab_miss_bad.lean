theorem localRule (a b : Nat) (z : Nat → Nat) (h : ∃ f : Nat → Nat, ∀ k, f k = k)
    (p : ∀ g : Nat → Nat, g a = b) : a = b := by
  obtain ⟨f, hf⟩ := h
  have e : z a = b := p z
  rw [hf] at e
  exact e
