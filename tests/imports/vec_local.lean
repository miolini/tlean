import Mathlib.Data.Fin.VecNotation

def takeVector (α : Type) (a b : α) : Fin 5 → α :=
  let v : Fin 5 → α := ![a, b, b, a, b]
  v
