import Mathlib.Data.Fin.VecNotation

theorem twist (x y a : Nat) (p : x = y) :
    @Eq.rec Nat x (fun _ _ => Nat) a y p = a := by rfl
