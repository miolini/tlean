import Mathlib.Data.Fin.VecNotation

theorem dependent (α : Type) (x : α) (r : x = x) (C : α → Type) (b c : C x) :
    @Eq.rec α x (fun y _ => C y) b x r = c := by rfl
