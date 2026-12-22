def pairRel (x y : Nat) : Prop := x = y
def pairAlias (x y : Nat) : Prop := pairRel x y
theorem exposeAlias (x y : Nat) (h : pairAlias x y) : pairRel x y := h
theorem foldAlias (x y : Nat) (h : pairRel x y) : pairAlias x y := h
