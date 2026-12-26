import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
lemma mem_zpowers_nat {G : Type*} [Group G] [Finite G] {x y : G}
    (h : y ∈ Subgroup.zpowers x) : ∃ k : ℕ, x ^ k = y := by
  exact (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 h)
lemma zpowers_sq {G : Type*} [Group G] [Finite G] {g y : G} (hg : g ^ 2 = 1)
    (hy : y ∈ Subgroup.zpowers g) : y = 1 ∨ y = g := by
  obtain ⟨k, rfl⟩ := mem_zpowers_nat hy
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [pow_mul, hg, one_pow]
  · right
    rw [pow_succ, pow_mul, hg, one_pow, one_mul]

lemma orderOf_mk_eq {G : Type*} [CommGroup G] [Finite G] {x g : G} (hg : g ^ 2 = 1)
    (hx : g ∉ Subgroup.zpowers x) :
    orderOf (QuotientGroup.mk (s := Subgroup.zpowers g) x) = orderOf x := by
  apply Nat.dvd_antisymm
  · exact orderOf_map_dvd (QuotientGroup.mk' _) x
  · apply orderOf_dvd_of_pow_eq_one
    have h1 : (QuotientGroup.mk (s := Subgroup.zpowers g) x) ^
        orderOf (QuotientGroup.mk (s := Subgroup.zpowers g) x) = 1 := pow_orderOf_eq_one _
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    rcases zpowers_sq hg h1 with h2 | h2
    · exact h2
    · exact absurd (by rw [← h2]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _) hx
