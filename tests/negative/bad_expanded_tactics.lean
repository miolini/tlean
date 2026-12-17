theorem bad_rw (a b : Nat) (h : a = b) (P : Nat -> Prop) (hp : P a) : P a := by
  rw [h]
  exact hp
