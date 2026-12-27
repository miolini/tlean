universe u v

def samePair (α β : Type u) : Type u := Prod α β

def packLevels (α : Type u) (β : Type v) (x : samePair α β) : Prod α β := x
