theorem implicitEq (n : Nat) : n = n := by exact Eq.refl n
theorem explicitEq (n : Nat) : n = n := by exact @Eq.refl Nat n
