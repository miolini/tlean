structure MyR where
  val : Nat

class MyClass (n : Nat) where
  ok : Prop

-- Missing LT MyR instance must be rejected
def badStmt (x : MyR) : Prop :=
  ∀ (N : Nat) [MyClass N], 0 < x
