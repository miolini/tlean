theorem modNat (a b : Nat) : a % b = Nat.mod a b := rfl
theorem mulMod (a b c : Nat) : a * b % c = (a * b) % c := rfl
theorem modAdd (a b c : Nat) : a % b + c = (a % b) + c := rfl
theorem smallAddMod (a b : Nat) : a + 1 % b = a + (1 % b) := rfl
theorem modDiv (a b c : Nat) : a % b / c = (a % b) / c := rfl
