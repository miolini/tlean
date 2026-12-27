theorem transfer (a b : Nat) (p : Nat → Prop) (h : a = b) (q : p a) : p b := by
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  rw [← h] at q
  rw [h] at q
  exact q
