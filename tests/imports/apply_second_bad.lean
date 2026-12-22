theorem t (P Q R : Prop) (f : P → Q → R) (p : P) (q : Q) : R := by
  apply f
  · exact p
  · exact p
