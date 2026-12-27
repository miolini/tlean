class Marked (α : Type) where
  tag : Nat

instance selfMark {α : Type} [h : Marked α] : Marked α := h

def needs {α : Type} [inst : Marked α] (_x : α) : Nat := @Marked.tag α inst
def sample : Nat := needs 0
