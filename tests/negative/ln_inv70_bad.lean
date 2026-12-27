theorem rewriteList (a b : Nat) (p : Nat → Prop) (h : a = b) (q : p a) : p b := by
  rw [h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h, h, ← h] at q
  exact q
