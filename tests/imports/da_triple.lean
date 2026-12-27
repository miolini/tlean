import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

abbrev ArgProduct (n : ℕ) : Type := (ZMod (2 ^ n))ˣ × ℤˣ × ℤˣ

theorem projectTriple (k : ℕ) (c4 c8 : (ZMod (2 ^ (k + 3)))ˣ →* ℤˣ) : ∃ φ : ArgProduct (k + 3) →* ℤˣ × ℤˣ × ℤˣ,
      ∀ g : ArgProduct (k + 3), φ g = (c4 g.1 * g.2.1, c8 g.1, g.2.1 * g.2.2) :=
    ⟨MonoidHom.mk' (fun g => (c4 g.1 * g.2.1, c8 g.1, g.2.1 * g.2.2)) (by
      intro a b
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show c4 (a.1 * b.1) * (a.2.1 * b.2.1) = (c4 a.1 * a.2.1) * (c4 b.1 * b.2.1)
        rw [map_mul, mul_mul_mul_comm]
      · show c8 (a.1 * b.1) = c8 a.1 * c8 b.1
        rw [map_mul]
      · show (a.2.1 * b.2.1) * (a.2.2 * b.2.2) = (a.2.1 * a.2.2) * (b.2.1 * b.2.2)
        rw [mul_mul_mul_comm]), fun g => rfl⟩
