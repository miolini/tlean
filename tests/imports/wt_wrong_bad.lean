import Mathlib.Algebra.Group.Prod

theorem idHom {B : Type} [CommGroup B] : ∃ φ : B × B →* B × B, ∀ g, φ g = (g.2, g.1) :=
  ⟨MonoidHom.mk' (fun g => (g.1, g.2)) (by
    intro a b
    refine Prod.ext ?_ ?_
    · rfl
    · rfl), fun _ => rfl⟩
