def keepType (α : Type) (x : α) : α := x

def keptNumeral : Nat := keepType Nat 4

def keptTruth : Prop := keepType Prop True

def keptFunction (p : Prop) : Prop := keepType (Prop → Prop) (fun q => q) p

theorem checkTruth (p : Prop) (q : Prop) (h : keptFunction q) : p := h

theorem checkNat : keepType Nat keptNumeral = 4 := by rfl
