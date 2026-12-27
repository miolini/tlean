import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

open Subgroup
abbrev G := ℤˣ × ℤˣ

def image (x y : G) : G ⧸ zpowers x :=
  QuotientGroup.mk' (zpowers y) y
