import Mathlib.NumberTheory.NumberField.CMField

open NumberField

def degreeHere (L : Type) [Field L] [NumberField L] : Prop :=
  Module.finrank ℚ (maximalRealSubfield L) = (true : Bool)
