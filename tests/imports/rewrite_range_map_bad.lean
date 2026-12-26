import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Int.Units

theorem range_eq {G : Type} [Group G] (f g : G →* ℤˣ) (hs : Function.Surjective g) :
    f.ker.index = Nat.card ℤˣ := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
