theorem bad (p q r : Prop) (f : p → q → r) (h : p) : r := by
  have g := f h
  exact g
