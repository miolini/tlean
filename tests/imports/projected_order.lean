import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

variable {G : Type*} [CommGroup G]

theorem projected (x g : G) :
    orderOf (QuotientGroup.mk (s := Subgroup.zpowers g) x) ∣ orderOf x := by
  exact orderOf_map_dvd (QuotientGroup.mk' _) x
