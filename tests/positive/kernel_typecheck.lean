-- Positive differential oracle test: Sort typing, impredicative Prop, poly id, beta & zeta reduction.
universe u

theorem sort_succ : Sort u = Sort u := rfl

theorem impredicative_prop (P : Prop) : (∀ (_ : Type u), P) → P :=
  fun h => h PUnit.{u + 1}

def polyId {α : Type u} (x : α) : α := x

theorem beta_and_zeta : (fun x : Nat => x) 42 = (let y := 42; y) := rfl
