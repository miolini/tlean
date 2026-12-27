universe u v

def nestedPair (α : Type u) (β : Type v) : Type (max u v) := Prod α β

def packLevels (α : Type u) (β : Type v) (x : nestedPair.{u,v} α (nestedPair β α)) :
    Prod α (Prod β α) := x
