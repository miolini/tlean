import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

open Subgroup
abbrev G := ℤˣ × ℤˣ

theorem hasSquare (x y : G) : ∃ z : G, (powMonoidHom 2 : G →* G) z = y ^ 2 :=
  ⟨x, by rw [powMonoidHom_apply]⟩
