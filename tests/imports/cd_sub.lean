import Mathlib.GroupTheory.OrderOfElement

theorem subFinite {A : Type} [Finite A] (p : A → Prop) : Finite (Subtype p) :=
  inferInstance
