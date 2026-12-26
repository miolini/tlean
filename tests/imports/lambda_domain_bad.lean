import Mathlib.Data.Nat.Basic

theorem grouped {α : Type} :
    (fun (x _y : α) => x) = (fun x : α => fun y : α => y) := by rfl
