import Mathlib.GroupTheory.OrderOfElement

theorem subFinite {A : Type} (p : A → Prop) : Finite (Subtype p) :=
  inferInstance
