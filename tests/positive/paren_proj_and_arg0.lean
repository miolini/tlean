structure PairBox where
  re : Nat
  im : Nat

def mkBox (x : Nat) : PairBox := PairBox.mk x 0

def getRe (x : Nat) : Nat := (mkBox x).re

def getReNested (x : Nat) : Nat := ((mkBox x)).re

def getReAsc (x : Nat) : Nat := ((mkBox x : PairBox)).re

structure BoxA where
  val : Nat

structure BoxB where
  val : Nat

class HasTag (α : Type) where
  tag : α → Nat

instance instHasTagA : HasTag BoxA := ⟨fun a => a.val⟩

instance instHasTagB : HasTag BoxB := ⟨fun b => b.val⟩

def readTagB (b : BoxB) : Nat := HasTag.tag b
