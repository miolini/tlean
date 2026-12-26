import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

variable {G : Type*} [CommGroup G]

theorem projected (x y g : G) :
    orderOf (QuotientGroup.mk (s := Subgroup.zpowers g) x) ∣ orderOf y := by
  exact orderOf_map_dvd (QuotientGroup.mk' _) x
