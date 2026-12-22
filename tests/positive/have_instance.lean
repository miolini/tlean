class Packet where
  size : Nat
def readSize [p : Packet] : Nat := @Packet.size p
def fromLocal (n : Nat) : Nat := by
  haveI : Packet := ⟨n⟩
  exact readSize
theorem localComputation (n : Nat) : fromLocal n = n := rfl
theorem inferredLocal (p : Prop) (h : p) : p := by
  have hx := h
  have : p := hx
  exact this
