import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

open Subgroup
abbrev G := ℤˣ × ℤˣ

theorem hasSquare (x : G) : ∃ y : G, (powMonoidHom 2 : G →* G) y = x ^ 2 :=
  ⟨x, by rw [powMonoidHom_apply]⟩
