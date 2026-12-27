import Mathlib.GroupTheory.Subgroup.Center

variable {H : Type} [Group H]

theorem fromSource {s : Set H} {x y : H} (hx : x ∈ s) : y ∈ Subgroup.closure s := by
  apply Subgroup.subset_closure
  exact hx
