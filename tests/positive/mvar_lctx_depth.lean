class MyC (α : Type) where
  v : α

structure Box (α : Type) [MyC α] where
  x : α

def t117_box_id (α : Type) [MyC α] (b : Box α) : Box α := b

def t117_box_named (α : Type) [MyC α] (_b : Box α) : Nat := 0

def t117_box_mid (α : Type) [MyC α] (x : Nat) (_b : Box α) (_y : Nat) : Nat := x

class MyD (n : Nat) where
  w : Nat

instance instMyD (n : Nat) : MyD n := ⟨n⟩

structure FnBox (n : Nat) [MyD n] where
  f : Nat → Nat

def t117_fn_box (N : Nat) (b : FnBox N) (x : Nat) : Nat := b.f x
