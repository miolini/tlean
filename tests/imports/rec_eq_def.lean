import Mathlib.Data.Fin.VecNotation

def transfer (x : Nat) (p : x = x) (a : Nat) : Nat := @Eq.rec Nat x (fun _ _ => Nat) a x p
