def myDouble (n : Nat) : Nat := n + n

theorem test_obtain_and (p q : Prop) (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp

theorem test_obtain_exists (h : ∃ n : Nat, n = 0) : ∃ m : Nat, m = 0 := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩

theorem test_rcases_and (a b : Prop) (h : a ∧ b) : b ∧ a := by
  rcases h with ⟨ha, hb⟩
  constructor
  · exact hb
  · exact ha

theorem test_rcases_or (a b : Prop) (h : a ∨ b) : b ∨ a := by
  rcases h with ha | hb
  · exact Or.inr ha
  · exact Or.inl hb

theorem test_unfold_show (n : Nat) : myDouble n = n + n := by
  unfold myDouble
  show n + n = n + n
  rfl

theorem test_rw_at (a b c : Nat) (h1 : a = b) (h2 : a = c) : b = c := by
  rw [h1] at h2
  exact h2

theorem test_simp_at (a b : Nat) (h : a + 0 = b) : a = b := by
  simp [Nat.add_zero a] at h
  exact h

theorem test_by_cases (p : Prop) : p ∨ ¬p := by
  by_cases hp : p
  · exact Or.inl hp
  · exact Or.inr hp

theorem test_subst (a b : Nat) (h : a = b) (p : Nat → Prop) (hp : p b) : p a := by
  subst h
  exact hp

theorem test_congr (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by
  congr

theorem test_specialize (f : Nat → Prop) (h : ∀ x : Nat, f x) : f 0 := by
  specialize h 0
  exact h

theorem test_clear (p q : Prop) (hp : p) (_hq : q) : p := by
  clear _hq
  exact hp

theorem test_exfalso (p : Prop) (hf : False) : p := by
  exfalso
  exact hf

theorem test_omega_refl (n : Nat) : n ≤ n := by
  omega
