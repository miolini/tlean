theorem bindApp (n m : Nat) : ((fun a : Nat => fun _b : Nat => a) n m) = n := by rfl
theorem bindLet (n m : Nat) : (let x := n; let _y := m; x) = n := by rfl
theorem bindProj (n m : Nat) : (fun a : Nat × Nat => a.1) (n, m) = n := by rfl
theorem depApp (A : Type) (x : A) : (fun T : Type => fun y : T => y) A x = x := by rfl
