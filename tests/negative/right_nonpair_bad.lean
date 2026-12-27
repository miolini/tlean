theorem rightPair (P Q R : Prop) (h : P ∨ R) (f : P → R) : R := by
  rcases h with p | ⟨q, r⟩
  · exact f p
  · exact r
