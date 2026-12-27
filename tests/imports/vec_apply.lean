import Mathlib.Data.Fin.VecNotation

def tripleVec (x y z : Nat) : Fin 3 → Nat := ![x, y, z]

theorem tripleHead (x y z : Nat) : tripleVec x y z 0 = x := by rfl
