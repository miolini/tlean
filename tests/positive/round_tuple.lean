def typedTriple : Nat × Nat × Nat := (1, 2, 3)
def nestedTriple : Nat × (Nat × Nat) := (1, (2, 3))
def inferredTriple := (1, 2, 3)
def ascribedPair := ((1, 2) : Nat × Nat)
theorem tupleOrder : typedTriple = @Prod.mk Nat (Nat × Nat) 1 (@Prod.mk Nat Nat 2 3) := rfl
def pick? : Nat := 1
def pick! : Nat := 2
def pick : Nat := 3
theorem suffixNames : (pick?, pick!, pick) = typedTriple := rfl
