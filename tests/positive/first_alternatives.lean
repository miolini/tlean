theorem firstB (P : Prop) (h : P) : P := by first | rfl | exact h

theorem firstC : 2 = 2 := by first | rfl | decide | simp | (simp; decide)

theorem firstD (P : Prop) (h : P) : P := by first | exact True.intro | assumption

theorem firstE (a b : Nat) (h : a = b) : a = b := by first | (rw [h]) | rfl | simp [h]

theorem firstM (x y : Nat) (h : x = y) : x = y := by first | (rw [← h]) | assumption
