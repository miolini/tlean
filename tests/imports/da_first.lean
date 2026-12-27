import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

abbrev ArgProduct (n : ℕ) : Type := (ZMod (2 ^ n))ˣ × ℤˣ × ℤˣ

theorem projected (k : ℕ) (c : (ZMod (2 ^ (k + 3)))ˣ →* ℤˣ) :
    ∃ f : ArgProduct (k + 3) →* ℤˣ, ∀ x, f x = c x.1 :=
  ⟨MonoidHom.mk' (fun g => c g.1) (by
    intro a b
    show c (a.1 * b.1) = c a.1 * c b.1
    rw [map_mul]), fun _ => rfl⟩
