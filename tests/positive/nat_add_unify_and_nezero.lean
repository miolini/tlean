-- Positive regression test: Nat.add WHNF folding and LitNat <-> Nat.add/Nat.succ unification

theorem nat_add_fold : Nat.add 2 1 = 3 := rfl

theorem nat_succ_fold : Nat.succ 2 = 3 := rfl

class MyNeZero (n : Nat) : Type where
  ok : Nat

instance instMyNeZeroAdd {n : Nat} : MyNeZero (Nat.add n 1) where
  ok := n

def getMyNeZero (n : Nat) [c : MyNeZero n] : Nat := @MyNeZero.ok n c

def nz3 : Nat := getMyNeZero 3

def nz7 : Nat := getMyNeZero 7

class MySuccNeZero (n : Nat) : Type where
  ok : Nat

instance instMySuccNeZero {n : Nat} : MySuccNeZero (Nat.succ n) where
  ok := n

def getMySuccNeZero (n : Nat) [c : MySuccNeZero n] : Nat := @MySuccNeZero.ok n c

def snz3 : Nat := getMySuccNeZero 3
