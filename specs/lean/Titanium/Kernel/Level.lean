namespace Titanium.Kernel

/-- Universe level expressions in the TitaniumLEAN kernel. -/
inductive Level where
  | zero : Level
  | succ : Level → Level
  | max : Level → Level → Level
  | imax : Level → Level → Level
  | param : Nat → Level
  deriving Repr

namespace Level

/-- Structural boolean equality on `Level` (purely constructive). -/
def eqb (a b : Level) : Bool :=
  match a with
  | .zero =>
    match b with
    | .zero => true
    | .succ _ => false
    | .max _ _ => false
    | .imax _ _ => false
    | .param _ => false
  | .succ a1 =>
    match b with
    | .zero => false
    | .succ b1 => eqb a1 b1
    | .max _ _ => false
    | .imax _ _ => false
    | .param _ => false
  | .max a1 a2 =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max b1 b2 => eqb a1 b1 && eqb a2 b2
    | .imax _ _ => false
    | .param _ => false
  | .imax a1 a2 =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max _ _ => false
    | .imax b1 b2 => eqb a1 b1 && eqb a2 b2
    | .param _ => false
  | .param a1 =>
    match b with
    | .zero => false
    | .succ _ => false
    | .max _ _ => false
    | .imax _ _ => false
    | .param b1 => a1 == b1

instance : BEq Level where
  beq := eqb

/-- Semantic evaluation of a universe level under a parameter valuation. -/
def eval (v : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval v l + 1
  | .max l1 l2 => Nat.max (eval v l1) (eval v l2)
  | .imax l1 l2 =>
    let b := eval v l2
    if b == 0 then 0 else Nat.max (eval v l1) b
  | .param id => v id

/-- Return true iff the level is `.zero`. -/
def isZero : Level → Bool
  | .zero => true
  | .succ _ => false
  | .max _ _ => false
  | .imax _ _ => false
  | .param _ => false

/-- A sufficient witness for `x <= upper`. Lean exports can contain
    `max u (max 1 u)` and equivalent nested maxima. -/
def covers (upper x : Level) : Bool :=
  x.isZero || eqb upper x ||
    match upper with
    | .max a b => covers a x || covers b x
    | .succ a =>
      match x with
      | .succ b => covers a b
      | .zero | .max _ _ | .imax _ _ | .param _ => covers a x
    | .zero | .param _ | .imax _ _ => false

/-- Smart constructor for `max` on already-normalized levels. -/
def mkMax (n1 n2 : Level) : Level :=
  if covers n2 n1 then n2
  else if covers n1 n2 then n1
  else .max n1 n2

/-- Keep maxima visible when comparing bounds at different offsets. -/
def pushSucc : Level → Level
  | .zero => .succ .zero
  | .succ x => .succ (.succ x)
  | .param i => .succ (.param i)
  | .imax x y => .succ (.imax x y)
  | .max x y => .max (pushSucc x) (pushSucc y)

/-- Reduce common cases before accumulating a long telescope of imax
    nodes. Both operands must still be valid, inferred sorts. -/
def piLevel (a b : Level) : Level :=
  if b.isZero || a.isZero || eqb a b || eqb a (.succ .zero) then b else .imax a b

/-- Constructive normalizer preserving semantic universe level valuation. -/
def normalize : Level → Level
  | .zero => .zero
  | .succ l => pushSucc (normalize l)
  | .max l1 l2 => mkMax (normalize l1) (normalize l2)
  | .imax l1 l2 =>
    let n1 := normalize l1
    let n2 := normalize l2
    if eqb n2 .zero then .zero
    else if covers n2 n1 || eqb n1 (.succ .zero) then n2
    else if covers n2 (.succ .zero) then mkMax n1 n2
    else .imax n1 n2
  | .param id => .param id

/-- To compare two differently grouped maxima, bound every summand of
    the lower expression. Equal successor offsets can be cancelled.
    Impredicative maxima are monotone in each argument. -/
def boundedBy (x upper : Level) : Bool :=
  match x with
  | .max l r => boundedBy l upper && boundedBy r upper
  | .succ l =>
    match upper with
    | .succ r => boundedBy l r
    | .zero | .max _ _ | .imax _ _ | .param _ => covers upper x
  | .imax l r =>
    match upper with
    | .imax a b => boundedBy l a && boundedBy r b
    | .zero | .succ _ | .max _ _ | .param _ => covers upper x
  | .zero | .param _ => covers upper x

/-- Look up a universe parameter `id` in parallel lists `params` and `args` (0 axioms). -/
def lookupLevelParam (params : List Nat) (args : List Level) (id : Nat) : Option Level :=
  match params with
  | [] => none
  | p :: ps =>
    match args with
    | [] => none
    | a :: as => if p == id then some a else lookupLevelParam ps as id

/-- Instantiate universe parameters in `l` using `params -> args` (0 axioms). -/
def subst (params : List Nat) (args : List Level) (l : Level) : Level :=
  match l with
  | .zero => .zero
  | .succ inner => .succ (subst params args inner)
  | .max l1 l2 => .max (subst params args l1) (subst params args l2)
  | .imax l1 l2 => .imax (subst params args l1) (subst params args l2)
  | .param id =>
    match lookupLevelParam params args id with
    | none => .param id
    | some replacement => replacement

/-- A parameter whose zero case can decide whether this level vanishes.
    A successor is positive regardless of its argument. -/
def zeroGuard : Level → Option Nat
  | .zero | .succ _ => none
  | .param p => some p
  | .imax _ b => zeroGuard b
  | .max a b =>
    match zeroGuard a with
    | some p => some p
    | none => zeroGuard b

def imaxGuard : Level → Option Nat
  | .zero | .param _ => none
  | .succ a => imaxGuard a
  | .imax _ b => zeroGuard b
  | .max a b =>
    match imaxGuard a with
    | some p => some p
    | none => imaxGuard b

def chooseGuard (x y : Level) : Option Nat :=
  match imaxGuard x with
  | some p => some p
  | none => imaxGuard y

def specialize (p : Nat) (r x : Level) : Level :=
  normalize (subst [p] [r] x)

/-- Try a structural bound first. If an imax is stuck on a parameter,
    require the same inequality with that parameter set to zero and
    set to a successor. Exhaustion cannot establish an inequality. -/
def casesLE : Nat → Level → Level → Bool
  | 0, x, y => boundedBy x y
  | n+1, x, y =>
    if boundedBy x y then true
    else match chooseGuard x y with
    | none => false
    | some p =>
      casesLE n (specialize p .zero x) (specialize p .zero y) &&
      casesLE n (specialize p (.succ (.param p)) x) (specialize p (.succ (.param p)) y)

def guardBudget : Nat := 16

/-- A positive answer needs a bound in each direction. -/
def equivalent (x y : Level) : Bool :=
  let a := normalize x
  let b := normalize y
  eqb a b || (casesLE guardBudget a b && casesLE guardBudget b a)

/-- Return true iff `x` occurs in `xs` (0 axioms). -/
def natInList (x : Nat) (xs : List Nat) : Bool :=
  match xs with
  | [] => false
  | y :: rest => if x == y then true else natInList x rest

/-- Return true iff `xs` has no duplicate elements (0 axioms). -/
def natListUnique (xs : List Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest => !natInList x rest && natListUnique rest

/-- Return true iff all `.param p` in `l` are listed in `allowed` (0 axioms). -/
def paramsIn (allowed : List Nat) (l : Level) : Bool :=
  match l with
  | .zero => true
  | .succ inner => paramsIn allowed inner
  | .max l1 l2 => paramsIn allowed l1 && paramsIn allowed l2
  | .imax l1 l2 => paramsIn allowed l1 && paramsIn allowed l2
  | .param id => natInList id allowed

end Level

end Titanium.Kernel
