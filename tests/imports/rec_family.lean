import Mathlib.Data.Fin.VecNotation

theorem dependent (α : Type) (x : α) (r : x = x) (C : α → Type) (b : C x) :
    @Eq.rec α x (fun y _ => C y) b x r = b := by rfl
