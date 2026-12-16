-- Adversarial negative differential oracle test: Prop : Prop and non-function application MUST be rejected.
theorem badPropType : Prop := Prop
def badApp := Prop Prop
