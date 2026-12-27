theorem kept (a b : Nat) : (fun k : Nat => (k = a) → k = a) b := fun h => h
