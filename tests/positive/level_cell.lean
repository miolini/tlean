universe u v

def nestedPair (α : Type u) (β : Type v) : Type (max u v) := Prod α β

def directLevels (α : Type u) (β : Type v) (x : nestedPair α β) : Prod α β := x

def closedLevels (α : Type) (β : Type) (x : nestedPair α (nestedPair β α)) : Prod α (Prod β α) := x

def mixedLevels (x : nestedPair Nat (nestedPair Prop Nat)) : Prod Nat (Prod Prop Nat) := x
