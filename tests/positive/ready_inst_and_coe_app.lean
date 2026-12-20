-- Positive regression test: ready-instance unification retry + general Coe.coe in iap and ap

structure MyA where
  v : Nat

structure MyB where
  w : Nat

instance : Coe MyA MyB := @Coe.mk MyA MyB (fun a => MyB.mk a.v)

def takeBImp {α : Type} (x : α) (_b : MyB) : α := x

def takeBExp (b : MyB) : Nat := b.w

def useImp (a : MyA) : Nat := takeBImp 7 a

def useExp (a : MyA) : Nat := takeBExp a

class BaseC (α : Type) where
  bval : Nat

class MidC (α : Type) where
  toBase : BaseC α
  mval : Nat

class TopC (α : Type) where
  toMid : MidC α
  tval : Nat

structure Box (α : Type) [b : BaseC α] where
  x : Nat

instance instBaseNat : BaseC Nat where
  bval := 1

instance instMidNat : MidC Nat where
  toBase := instBaseNat
  mval := 1

instance instTopNat : TopC Nat where
  toMid := instMidNat
  tval := 2

instance instBaseBool : BaseC Bool where
  bval := 3

instance instMidBool : MidC Bool where
  toBase := instBaseBool
  mval := 3

instance instTopBool : TopC Bool where
  toMid := instMidBool
  tval := 4

def combine {α : Type} [ta : TopC α] {β : Type} [tb : TopC β]
    (_b : @Box α (@MidC.toBase α (@TopC.toMid α ta))) (_f : α → β) :
    @Box β (@MidC.toBase β (@TopC.toMid β tb)) :=
  @Box.mk β (@MidC.toBase β (@TopC.toMid β tb)) 42

def mkNatBox : Box Nat := @Box.mk Nat instBaseNat 42

def testDiamond (f : Nat → Bool) : Box Bool :=
  combine mkNatBox f
