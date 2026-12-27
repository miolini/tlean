class Marked (α : Type) where
  tag : Nat

instance markedNat : Marked Nat where
  tag := 7

instance selfMark {α : Type} [h : Marked α] : Marked α := h

def needs {α : Type} [inst : Marked α] (_x : α) : Nat := @Marked.tag α inst
def sample : Nat := needs true
