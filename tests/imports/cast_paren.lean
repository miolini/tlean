import Mathlib.Data.Int.Cast.Basic

theorem basic (n : Nat) : (↑(n + 1) : Int) = Int.ofNat (n + 1) := rfl
