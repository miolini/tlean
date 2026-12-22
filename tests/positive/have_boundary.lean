theorem chain (p q r : Prop) (f : p → q → r) (h : p) : q → r := by
  have g := f h
  exact g

theorem localArg (p q : Prop) (f : p → q) (simp : p) : q := f simp
