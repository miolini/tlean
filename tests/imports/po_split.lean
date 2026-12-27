import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

variable {A B : Type} [CommGroup A] [CommGroup B]


variable (c4 c8 : A →* B) (φ : (A × B × B) →* B × B × B)
variable (hφ : ∀ g : A × B × B, φ g = (c4 g.1 * g.2.1, c8 g.1, g.2.1 * g.2.2))

theorem fromKernel (hr : ∀ g : A × B × B, φ g = (c4 g.1 * g.2.1, c8 g.1, g.2.1 * g.2.2)) : φ.ker ≤ ⊤ := by
  rintro ⟨u, e1, e2⟩ hg
  rw [MonoidHom.mem_ker, hr] at hg
  simp only [Prod.mk_eq_one] at hg
  obtain ⟨hg1, hg2, hg3⟩ := hg
  exact Subgroup.mem_top _
