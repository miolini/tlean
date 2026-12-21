class Packet where
  size : Nat
def readSize [p : Packet] : Nat := @Packet.size p
def fromLocal (n : Nat) : Nat := by
  haveI : Packet := ⟨n⟩
  exact readSize
def leaked : Nat := readSize
