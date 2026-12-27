import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open Classical
variable {L : Type*} [Field L] [Algebra ℚ L]

abbrev ResidueClass (e : ℕ) : Type :=
  (ZMod (2 ^ (e + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (e + 2)))ˣ)

def residueClass (e : ℕ) (u : (ZMod (2 ^ (e + 2)))ˣ) : ResidueClass e := QuotientGroup.mk u

def chosenAction (e : ℕ) (z : L) (A : IntermediateField ℚ L) (σ : A ≃ₐ[ℚ] A) (a : A) : ResidueClass e :=
  if h : ∃ u : (ZMod (2 ^ (e + 2)))ˣ,
    ((σ a : A) : L) = z ^ (u : ZMod (2 ^ (e + 2))).val + z⁻¹ ^ (u : ZMod (2 ^ (e + 2))).val
  then residueClass e (Classical.choose h) else z
