class T114Base (α : Type) where
  tag : Nat

class T114Sub (α : Type) [T114Base α] where
  val : Nat

instance t114_base_nat : T114Base Nat := ⟨1⟩

instance t114_sub_nat : T114Sub Nat := ⟨7⟩

def t114_use {α : Type} [T114Base α] [T114Sub α] (x : α) : α := x

def t114_nat (n : Nat) : Nat := t114_use n

def t114_id {α : Type} [T114Base α] (x : α) : α := x
