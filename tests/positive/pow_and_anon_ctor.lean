theorem anon3And (A B C : Prop) (a : A) (b : B) (c : C) : A ∧ B ∧ C := ⟨a, b, c⟩

theorem anon4And (A B C D : Prop) (a : A) (b : B) (c : C) (d : D) : A ∧ B ∧ C ∧ D :=
  ⟨a, b, c, d⟩

theorem anonNestedAnd (A B C : Prop) (a : A) (b : B) (c : C) : A ∧ B ∧ C :=
  ⟨a, ⟨b, c⟩⟩

theorem anonTailPair (A B C : Prop) (a : A) (p : B ∧ C) : A ∧ B ∧ C :=
  ⟨a, p⟩
