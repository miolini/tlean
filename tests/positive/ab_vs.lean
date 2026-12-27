theorem localRule (a b : Nat) (h : ∃ f : Nat → Nat, ∀ k, f k = k)
    (p : ∀ g : Nat → Nat, g a = b) : b = a := by
  obtain ⟨f, hf⟩ := h
  have e : f a = b := p f
  rw [hf] at e
  exact e.symm
