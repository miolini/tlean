theorem bad (a b : Nat) : (fun k : Nat => (k = b) → k = a) b := fun h => h
