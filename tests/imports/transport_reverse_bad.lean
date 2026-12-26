theorem transportBack {α : Type} (P : α → Prop) (x y z : α) (h : x = y) (hy : P z) : P x := by
  exact h ▸ hy
