import Mathlib.GroupTheory.OrderOfElement

theorem wrongOrder {G : Type*} [Group G] (x : G) (hx : x ^ 2 = 1) (hne : x ≠ 1) :
    orderOf x = 3 := by
  rw [orderOf_eq_prime hx hne]
