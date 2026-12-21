namespace Base
structure Carrier where
  size : Nat
end Base
structure Child extends Base.Carrier where
  extra : Nat
  bound : size = extra
def inherited (c : Child) : Nat := c.size
theorem inherited_eq (c : Child) : c.size = c.toCarrier.size := rfl
theorem inherited_bound (c : Child) : c.extra = c.size := c.bound
