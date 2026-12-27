import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Subgroup.Center

def Condition : Prop :=
  ∀ (H G : Type) [Group H] [CommGroup G] (π : H →* G), Function.Surjective π →
    π.ker ≤ Subgroup.center H → ∀ D : Subgroup H, D.map π = ⊤ →
    (D ⊓ π.ker = ⊥ ∨ (D = ⊤ ∧ ∀ x ∈ D, ∀ y ∈ D, x * y = y * x)) →
    ∀ x y : H, x ∈ D → y ∈ D → x * y = y * x

theorem close : Condition := by
  intro H G _ _ π _hsurj _hker D _hD hcase x y hx hy
  rcases hcase with hcomp | ⟨_hDtop, hDab⟩
  ·
    have inside : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a := by
      intro a ha b hb
      have hmem : a * b * (b * a)⁻¹ ∈ D ⊓ π.ker := by
        refine ⟨D.mul_mem (D.mul_mem ha hb) (D.inv_mem (D.mul_mem hb ha)), ?_⟩
        refine MonoidHom.mem_ker.mpr ?_
        rw [map_mul, map_inv, map_mul, map_mul, mul_comm (π a) (π b), mul_inv_cancel]
      rw [hcomp, Subgroup.mem_bot] at hmem
      exact mul_inv_eq_one.mp hmem
    exact inside x hx y hy
  · exact hDab x hx y hy
