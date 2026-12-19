class BoxAdd (α : Type) where
  add : α → α → α

instance instBoxAddNat : BoxAdd Nat := ⟨Nat.add⟩

def t119_box_add (a b : Nat) : Nat := BoxAdd.add a b

def mySum {α : Type} (n : Nat) (f : α → Nat) (x : α) : Nat := f x + n

def t119_sum_lam {β : Type} (g : β → Nat → Nat) (b : β) (k : Nat) : Nat :=
  mySum k (fun i => g b i) 0
