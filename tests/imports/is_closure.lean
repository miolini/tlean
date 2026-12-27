import Mathlib.GroupTheory.Subgroup.Center

variable {H : Type} [Group H]

theorem fromSource {s : Set H} {x : H} (hx : x ∈ s) : x ∈ Subgroup.closure s := by
  apply Subgroup.subset_closure
  exact hx
