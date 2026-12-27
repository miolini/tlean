class Marked (α : Type) where
  tag : Nat

instance markedNat : Marked Nat where
  tag := 7

instance pairMark {α : Type} [h : Marked α] : Marked (α × α) where
  tag := @Marked.tag α h

instance selfMark {α : Type} [h : Marked α] : Marked α := h

def needs {α : Type} [inst : Marked α] (_x : α) : Nat := @Marked.tag α inst
def sample : Nat := needs ((0, 0) : Nat × Nat)
