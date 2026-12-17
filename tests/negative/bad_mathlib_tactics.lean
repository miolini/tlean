theorem bad_use_cleared (p q : Prop) (hp : p) (hq : q) : q := by
  clear hq
  exact hq
