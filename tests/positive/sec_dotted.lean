structure Item where
  val : Nat
section
variable (n : Nat) (item : Item)
def read : Nat := item.val
end
def later (i : Item) : Nat := read i
