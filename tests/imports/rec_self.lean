import Mathlib.Data.Fin.VecNotation

theorem selfTransport (x : Nat) (p : x = x) (a : Nat) :
    @Eq.rec Nat x (fun _ _ => Nat) a x p = a := by rfl
