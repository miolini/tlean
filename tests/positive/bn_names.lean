theorem useBoth (h g : ∀ a b : Nat, a = b) (x y : Nat) : x = y := Eq.trans (h x x) (g x y)
