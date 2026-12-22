theorem useId (p q : Prop) : (p → p) ∧ (q → q) := by
  refine ⟨fun h => ?_, fun k => ?_⟩
  · exact k
  · exact h
