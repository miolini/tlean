import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

theorem wrongQuotientOrder {G : Type*} [CommGroup G] {x g : G} :
    orderOf (QuotientGroup.mk (s := Subgroup.zpowers g) x) = orderOf g := by
  rfl
