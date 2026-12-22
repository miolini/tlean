def pairRel (x y : Nat) : Prop := x = y
def pairAlias (x y : Nat) : Prop := pairRel x y
theorem exposeAlias (x y : Nat) (h : pairAlias x y) : pairRel y x := h
