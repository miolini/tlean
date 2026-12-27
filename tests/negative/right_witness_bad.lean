theorem rightWitness (P : Prop) (h : P ∨ ∃ x : Nat, x = 1) (k : P → ∃ x : Nat, x = 1) :
    ∃ x : Nat, x = 1 := by
  rcases h with p | ⟨w, hw⟩
  · exact k p
  · exact ⟨2, hw⟩
