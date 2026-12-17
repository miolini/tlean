def myId {α : Type} (x : α) : α := x
#check myId 42
#check @myId _ 42

class MyInhabited (α : Type) where
  default : α

instance : MyInhabited Nat where
  default := 0

#check (MyInhabited.default : Nat)

class MyAdd (α : Type) where
  add : α → α → α

instance : MyAdd Nat where
  add := fun a _ => a

def dbl {α : Type} [MyAdd α] (x : α) : α := MyAdd.add x x
#check dbl 5

structure Box (α : Type) where
  val : α

instance {α : Type} [MyInhabited α] : MyInhabited (Box α) where
  default := Box.mk MyInhabited.default

#check (MyInhabited.default : Box Nat)
