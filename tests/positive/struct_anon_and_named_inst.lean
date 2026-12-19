structure T113Box where
  a : Nat
  b : Nat
  c : Nat

def t113_mk : T113Box := ⟨1, 2, 3⟩

class T113CF (F : Type) (γ : F → Type) where
  coe : ∀ (f : F), γ f

def t113_g : T113Box → Type := fun _ => Nat → Nat

instance t113_inst : T113CF T113Box t113_g := ⟨fun x n => x.a + n⟩

def t113_use (x : T113Box) (n : Nat) : Nat := @T113CF.coe T113Box t113_g t113_inst x n
