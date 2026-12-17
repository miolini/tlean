class MyInhabited (α : Type) where
  default : α

#check (MyInhabited.default : Nat)
