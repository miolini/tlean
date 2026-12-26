def consume (f : Nat → Nat) : Nat := f 1

theorem identityFun : consume (fun x => x) = 1 := by
  exact Eq.refl (consume fun x => x)
