import Mathlib.Algebra.Group.Prod

theorem idHom {B : Type} [CommGroup B] : ∃ φ : B × B →* B × B, ∀ g, φ g = g :=
  ⟨MonoidHom.mk' (fun g => (g.1, g.2)) (by
    intro a b
    refine Prod.ext ?_ ?_
    · show a.1 * b.1 = a.1 * b.1
      rfl
    · rfl), fun _ => rfl⟩
