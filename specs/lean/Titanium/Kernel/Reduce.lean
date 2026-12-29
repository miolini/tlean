import Titanium.Kernel.Inductive

namespace Titanium.Kernel

/-- The evaluator may use the following equations only after checking
    both sides with fresh variables in the given environment. The
    successor branch refers to the operation before specialization. -/
def natEquations (op : Nat → Nat → Nat) (base : Nat → Nat)
    (step : Nat → Nat → Nat) : Prop :=
  (∀ a, op a 0 = base a) ∧ (∀ a b, op a (b+1) = step a (op a b))

/-- A legacy decision uses nested recursors on one parameter,
    two minors and a proof field in each constructor. -/
def divDecisionHeader (kind params motives minors indices rules : Nat) : Bool :=
  kind == 5 && params == 1 && motives == 1 && minors == 2 && indices == 0 &&
    Nat.blt 0 rules

def divDecisionRule (ctor expected fields binders fn arg side : Nat) : Bool :=
  ctor == expected && fields == 1 && binders == 5 && fn == 2 - side && arg == 0

def divDecisionRoute (observed mapped kind index side fields : Nat)
    (typed rule : Bool) : Bool :=
  observed == mapped && kind == 4 && index == side && fields == 1 && typed && rule

def divDecisionReady (outer inner : Nat) (matchesTest negative positive : Bool) : Bool :=
  Nat.blt 0 outer && outer == inner && matchesTest && negative && positive

def natTestEquations (op : Nat → Nat → Bool) (zeroSucc : Bool) : Prop :=
  op 0 0 = true ∧ (∀ b, op 0 (b+1) = zeroSucc) ∧
  (∀ a, op (a+1) 0 = false) ∧ (∀ a b, op (a+1) (b+1) = op a b)

/-- Little-endian decimal digits. A completed column emits its low digit
    and carries the quotient to the next column. -/
def decimalValue : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * decimalValue ds

/-- Little-endian columns for natural arithmetic beyond the decimal
    literal limit. A run records its exclusive end and repeated limb.
    Zero has a one-column representation in scratch space. -/
def limbRadix : Nat := 4294967296
def limbLimit : Nat := 1048576
def limbRunSlots : Nat := 4194304

def limbValue : List Nat → Nat
  | [] => 0
  | d :: ds => d + limbRadix * limbValue ds

def limbRunKey (stop digit : Nat) : Nat := stop * limbRadix + digit

def limbRunHit (prev key parent stop digit : Nat) : Bool :=
  prev == parent && key == limbRunKey stop digit

def limbRunExtend (earlier : List Nat) (stop digit : Nat) : List Nat :=
  earlier ++ List.replicate (stop - earlier.length) digit

def limbSplit (total : Nat) : Nat × Nat := (total % limbRadix, total / limbRadix)

def limbScale (digit factor carry : Nat) : Nat × Nat :=
  limbSplit (digit * factor + carry)

def limbProduct (x y stored carry : Nat) : Nat × Nat :=
  limbSplit (x * y + stored + carry)

def limbLinear (sub : Bool) (x y carry : Nat) : Nat × Nat :=
  limbSplit (x + (if sub then limbRadix - 1 - y else y) + carry)

def limbShiftPair (left : Bool) (x adjacent factor : Nat) : Nat :=
  if left then (x * factor) % limbRadix + adjacent / (limbRadix / factor)
  else x / factor + adjacent % factor * (limbRadix / factor)

/-- A maximal column can be represented as a carry and one
    subtraction. An incoming carry across a run of maximal columns
    then contributes zero to the product at every interior column. -/
def limbMultiplier (digit carry : Nat) : Nat × Nat × Nat :=
  if digit + carry < limbRadix - 1 then (digit + carry, 0, 0)
  else (0, limbRadix - (digit + carry), 1)

def limbArithmetic (largeX largeY wideX wideY add mul succ : Bool) : Bool :=
  largeX || largeY || ((add || mul || succ) && (wideX || wideY))

def limbRebase (radix scale x carry : Nat) : Nat × Nat :=
  ((x * scale + carry) % radix, (x * scale + carry) / radix)

def limbShiftSize (length skip top split : Nat) : Nat :=
  length + skip + (if top < split then 0 else 1)


/-- A squaring step preserves the product of the accumulated value
    and the unconsumed power. The last bit needs no further square. -/
def limbPowStep (acc base n : Nat) : Nat × Nat × Nat :=
  (if n % 2 == 1 then acc * base else acc,
   if n > 1 then base * base else base, n / 2)

/-- Append a single binary digit to a reduced remainder. Test the
    complement before doubling so every live sum fits in a word. -/
def limbWordPush (r d bit : Nat) : Nat :=
  let doubled := if r < d - r then r + r else r - (d - r)
  if doubled + bit == d then 0 else doubled + bit

def limbAlign (numerator divisor gap : Nat) : Nat :=
  if numerator < divisor * 2^gap then gap - 1 else gap

def limbDivStep (q r d k : Nat) : Nat × Nat :=
  (q + 2^k, r - d * 2^k)

def limbDivisionResult (quotient : Bool) (n d : Nat) : Nat :=
  if quotient then n / d else n % d

def limbPowerBound : Nat := limbLimit * 32

/-- Bring down one digit, including the previous remainder at the
    next higher position. A divisor at most the radix fits this step. -/
def limbShortDiv (r digit divisor : Nat) : Nat × Nat :=
  ((r * limbRadix + digit) / divisor, (r * limbRadix + digit) % divisor)

def limbWidth (len bits : Nat) : Nat := (len - 1) * 32 + bits

def limbPowerRoute (wordExponent wideBase : Bool) (n : Nat) : Bool :=
  wordExponent && (wideBase || decide (128 < n))

/-- Codes 1, 2 and 3 select conjunction, disjunction and exclusive
    disjunction. The operation is installed only after matching all four
    Boolean inputs and the zero and successor equations on fresh terms. -/
def limbTruth (code : Nat) (a b : Bool) : Bool :=
  if code == 1 then a && b else if code == 2 then a || b else a != b

def limbBitStep (f : Bool → Bool → Bool) (x y r : Nat) : Nat :=
  if f (decide (x % 2 = 1)) (decide (y % 2 = 1)) then r + r + 1 else r + r

def limbBitFold (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _+1, 0, y => if f false true then y else 0
  | _+1, x+1, 0 => if f true false then x+1 else 0
  | k+1, x+1, y+1 =>
    limbBitStep f (x+1) (y+1) (limbBitFold f k ((x+1)/2) ((y+1)/2))

def limbBitOp (code x y : Nat) : Nat :=
  limbBitFold (limbTruth code) (x+1) x y

/-- The worker starts at fuel x+1. Its proof argument is irrelevant.
    Both zero branches apply even when only one argument is zero.
    The step decreases fuel exactly once. -/
def limbBitEquations (op : Nat → Nat → Nat) (work : Nat → Nat → Nat → Nat)
    (f : Bool → Bool → Bool) : Prop :=
  (∀ x y, op x y = work (x+1) x y) ∧
  (∀ k y, work (k+1) 0 y = if f false true then y else 0) ∧
  (∀ k x, work (k+1) (x+1) 0 = if f true false then x+1 else 0) ∧
  (∀ k x y, x+1 ≤ k → work (k+1) (x+1) (y+1) =
    limbBitStep f (x+1) (y+1) (work k ((x+1)/2) ((y+1)/2)))

def limbGate (schema table entry left right low high : Bool) : Bool :=
  schema && table && entry && left && right && low && high

def limbSelect (id andId orId xorId : Nat) : Nat :=
  if id == 0 then 0 else if id == andId then 1 else
    if id == orId then 2 else if id == xorId then 3 else 0

/-- A conditional wrapper is transparent on a variable if both
    branches return that variable and the guard is the checked
    equality test on the same input. -/
def limbEager (guard : Bool) (no yes : Nat) : Nat := if guard then yes else no

/-- A packed natural contains its exact length followed by pairs of
    adjacent 32-bit digits. The last high digit is zero at odd lengths.
    A hash only selects the first candidate. -/
def magIndexSlots : Nat := 1048576
def magPayloadWords : Nat := 805306368
def magPair (lo hi : Nat) : Nat := lo + hi * limbRadix
def magUnpair (word : Nat) : Nat × Nat :=
  (word % limbRadix, word / limbRadix)
def magStoredWords (len : Nat) : Nat := 1 + (len+1)/2
def magDenseId (digits used : Nat) : Nat := digits + limbRunSlots + used + 1
def magDenseHit (x y : List Nat) : Bool := x == y
def magDense (len runs : Nat) : Bool := decide (len < 8 * runs)
def magDigitCap : Nat := 38

def magDenseRoom (used len : Nat) : Bool :=
  decide (used + magStoredWords len ≤ magPayloadWords)

def magDenseAddress (start id : Nat) : Nat := start + (id - 1)

def magRunCount (changes : Nat) : Nat := 1 + changes

def magUseDecimal (len digits : Nat) : Bool :=
  decide (len ≤ 4) && decide (digits ≤ magDigitCap)

def magHashStep (h w : Nat) : Nat :=
  limbBitOp 3 ((h * 1099511628211) % 2^64) w

def magHashHome (h : Nat) : Nat :=
  ((h * 11400714819323198485 % 2^64) / limbRadix) % magIndexSlots

def magSlotNext (i : Nat) : Nat := (i+1) % magIndexSlots

def limbCode (slots id : Nat) : Nat := slots + id

def decimalColumn (x y stored carry : Nat) : Nat × Nat :=
  let total := x * y + stored + carry
  (total % 10, total / 10)

def decimalAppend (acc d : Nat) : Nat := acc * 10 + d

def decimalPower (x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => decimalPower x n * x

/-- A neutral major premise can be expanded only for a nonrecursive,
    non-indexed structure in Type. The projection spine follows the
    verified field order of its single constructor. -/
def canExpandMajor (constructors indices : Nat) (recursive prop eta : Bool) : Bool :=
  constructors == 1 && indices == 0 && !recursive && !prop && eta

/-- A published recursor rule identifies its major's constructor.
    Its owner must already have a structure certificate for this
    constructor and the declared number of parameters. -/
def auxiliaryEtaOwner (ctorKind ownerKind structureFlag registered ctor params stored : Nat) : Bool :=
  ctorKind == 4 && ownerKind == 3 && structureFlag == 1 &&
    registered == ctor && params + 1 == stored

/-- An auxiliary recursor shares the outer family's telescope. The
    neutral major's own type supplies the constructor parameters.
    Replace the head at exactly the recorded depth. -/
def auxiliaryMajorPrefix (owner ctor : Nat) : Nat → Expr → Option Expr
  | 0, e =>
    match e with
    | .const id us => if id == owner then some (.const ctor us) else none
    | .bvar _ => none
    | .sort _ => none
    | .app _ _ => none
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj _ _ _ => none
  | n+1, e =>
    match e with
    | .app f x =>
      match auxiliaryMajorPrefix owner ctor n f with
      | some prefixFn => some (.app prefixFn x)
      | none => none
    | .bvar _ => none
    | .sort _ => none
    | .const _ _ => none
    | .lam _ _ => none
    | .forallE _ _ => none
    | .letE _ _ _ => none
    | .lit _ => none
    | .proj _ _ _ => none

def majorFields (structureId : Nat) (major : Expr) (count : Nat) : List Expr :=
  (List.range count).map (fun i => Expr.proj structureId i major)

/-- Both quotient eliminators apply their minor premise to the object
    held by the quotient constructor. Arguments are in declaration order. -/
def quotientMinor (induction : Bool) (fn partialFn : Expr) : Expr :=
  if induction then fn else partialFn

/-- Native natural literals occupy a single unsigned word. Leave terms that
    need more space unreduced. Successor uses the addition branch with one. -/
def checkedNatBinary (multiply : Bool) (a b : Nat) : Option Nat :=
  let value := if multiply then a * b else a + b
  if value < 2^64 then some value else none

/-- Expanding registered addition on a concrete right operand leaves
    precisely that many successor constructors around its left operand. -/
def offsetSteps (step : Expr → Expr) (x : Expr) : Nat → Expr
  | 0 => x
  | n + 1 => step (offsetSteps step x n)

def offsetPair (inner outer target : Nat) : Bool :=
  match checkedNatBinary false inner outer with
  | some n => n == target
  | none => false

/-- A failed alignment is inconclusive. A conflict requires two
    applications of the registered addition with a shared left argument
    and distinct, fully reduced natural offsets. -/
def offsetConflict (registered shared leftWord rightWord : Bool) (a b : Nat) : Bool :=
  registered && shared && leftWord && rightWord && a != b

/-- The comparison can either proceed normally, succeed, or reject a
    witnessed offset conflict. Only the second case accepts a term. -/
def headVerdict (conflict equal : Bool) : Nat :=
  if conflict then 2 else if equal then 1 else 0

/-- With a symbolic left operand, reduce addition by the literal one
    to successor. The closed arithmetic path retains its overflow guard. -/
def symbolicAddOne (adding leftLiteral rightLiteral : Bool) (right succId : Nat) : Bool :=
  adding && !leftLiteral && rightLiteral && right == 1 && succId != 0

/-- Collect the application spine `(head, args)` in left-to-right order (0 axioms). -/
def getAppFnArgsAux (e : Expr) (acc : List Expr) : Expr × List Expr :=
  match e with
  | .app fn arg => getAppFnArgsAux fn (arg :: acc)
  | .bvar i => (.bvar i, acc)
  | .sort u => (.sort u, acc)
  | .const n ls => (.const n ls, acc)
  | .lam ty b => (.lam ty b, acc)
  | .forallE ty b => (.forallE ty b, acc)
  | .letE ty v b => (.letE ty v b, acc)
  | .lit l => (.lit l, acc)
  | .proj s idx t => (.proj s idx t, acc)

/-- Decompose an application `f a1 ... an` into `(f, [a1, ..., an])` (0 axioms). -/
def getAppFnArgs (e : Expr) : Expr × List Expr :=
  getAppFnArgsAux e []

/-- Rebuild an application `fn a1 ... an` from a list of arguments (0 axioms). -/
def mkAppList (fn : Expr) (args : List Expr) : Expr :=
  match args with
  | [] => fn
  | a :: rest => mkAppList (.app fn a) rest

/-- Drop the first `n` elements from a list of expressions (0 axioms). -/
def listDrop (n : Nat) (xs : List Expr) : List Expr :=
  match n with
  | 0 => xs
  | n' + 1 =>
    match xs with
    | [] => []
    | _ :: rest => listDrop n' rest

/-- Take the first `n` elements from a list of expressions (0 axioms). -/
def listTake (n : Nat) (xs : List Expr) : List Expr :=
  match n with
  | 0 => []
  | n' + 1 =>
    match xs with
    | [] => []
    | x :: rest => x :: listTake n' rest

/-- Index into a list of expressions without stdlib `Classical` dependencies (0 axioms). -/
def listGetOpt (xs : List Expr) (idx : Nat) : Option Expr :=
  match xs with
  | [] => none
  | x :: rest =>
    match idx with
    | 0 => some x
    | idx' + 1 => listGetOpt rest idx'

/-- Perform spine-unwrapping iota-reduction or `Quot.lift` computation on an application `e` (0 axioms). -/
def reduceAppHead (whnfStep : Expr → Expr) (env : Env) (e : Expr) : Option Expr :=
  let (fn, args) := getAppFnArgs e
  match fn with
  | .const fnName ls =>
    match env.findRec fnName with
    | some recInfo =>
      let majorIdx := recInfo.numParams + recInfo.numMotives + recInfo.numMinors + recInfo.numIndices
      if ls.length == recInfo.levelParams.length then
        match listGetOpt args majorIdx with
        | none => none
        | some major =>
          let majorWhnf := whnfStep major
          let (mHead, mArgs) := getAppFnArgs majorWhnf
          match mHead with
          | .const ctorName _ =>
            match findRecRule recInfo.rules ctorName with
            | none => none
            | some rule =>
              if mArgs.length == recInfo.numParams + rule.numFields then
                let prefixArgs := listTake (recInfo.numParams + recInfo.numMotives + recInfo.numMinors) args
                let fields := listTake rule.numFields (listDrop recInfo.numParams mArgs)
                let extraArgs := listDrop (majorIdx + 1) args
                let rhs := Expr.substLevels recInfo.levelParams ls rule.rhs
                some (mkAppList rhs (prefixArgs ++ fields ++ extraArgs))
              else
                none
          | .bvar _ => none
          | .sort _ => none
          | .app _ _ => none
          | .lam _ _ => none
          | .forallE _ _ => none
          | .letE _ _ _ => none
          | .lit _ => none
          | .proj _ _ _ => none
      else
        none
    | none =>
      match env.quotLiftName with
      | none => none
      | some qLift =>
        if fnName == qLift && ls.length == 2 then
          match env.quotMkName with
          | none => none
          | some qMk =>
            match listGetOpt args 3 with
            | none => none
            | some f =>
              match listGetOpt args 5 with
              | none => none
              | some major =>
                let majorWhnf := whnfStep major
                let (mHead, mArgs) := getAppFnArgs majorWhnf
                match mHead with
                | .const cName mLs =>
                  if cName == qMk && mLs.length == 1 && mArgs.length == 3 then
                    match listGetOpt mArgs 2 with
                    | none => none
                    | some a =>
                      let extraArgs := listDrop 6 args
                      some (mkAppList (.app f a) extraArgs)
                  else
                    none
                | .bvar _ => none
                | .sort _ => none
                | .app _ _ => none
                | .lam _ _ => none
                | .forallE _ _ => none
                | .letE _ _ _ => none
                | .lit _ => none
                | .proj _ _ _ => none
        else
          none
  | .bvar _ => none
  | .sort _ => none
  | .app _ _ => none
  | .lam _ _ => none
  | .forallE _ _ => none
  | .letE _ _ _ => none
  | .lit _ => none
  | .proj _ _ _ => none

/-- Fuel-bounded weak head normal form reduction (beta, delta, zeta, iota, quot, proj, nat-lit). Constructive (0 axioms). -/
def whnf (fuel : Nat) (env : Env) (e : Expr) : Expr :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
    match e with
    | .bvar _ => e
    | .sort _ => e
    | .lam _ _ => e
    | .forallE _ _ => e
    | .lit l =>
      match l with
      | .natVal 0 =>
        match env.natZeroName with
        | some z => .const z []
        | none => e
      | .natVal (n + 1) =>
        match env.natSuccName with
        | some s => .app (.const s []) (.lit (.natVal n))
        | none => e
      | .strVal _ => e
    | .proj sName idx target =>
      let target' := whnf fuel' env target
      match env.findStruct sName with
      | none => .proj sName idx target'
      | some si =>
        let (tHead, tArgs) := getAppFnArgs target'
        match tHead with
        | .const cName _ =>
          if cName == si.ctorName && tArgs.length == si.numParams + si.fieldTypes.length then
            match listGetOpt tArgs (si.numParams + idx) with
            | some fld => whnf fuel' env fld
            | none => .proj sName idx target'
          else
            .proj sName idx target'
        | .bvar _ => .proj sName idx target'
        | .sort _ => .proj sName idx target'
        | .app _ _ => .proj sName idx target'
        | .lam _ _ => .proj sName idx target'
        | .forallE _ _ => .proj sName idx target'
        | .letE _ _ _ => .proj sName idx target'
        | .lit _ => .proj sName idx target'
        | .proj _ _ _ => .proj sName idx target'
    | .const name ls =>
      match env.find name with
      | none => e
      | some d =>
        if ls.length == d.levelParams.length then
          match d.value with
          | none => e
          | some v => whnf fuel' env (Expr.substLevels d.levelParams ls v)
        else
          e
    | .letE _ val body =>
      whnf fuel' env (Expr.instantiate val 0 body)
    | .app fn arg =>
      let fn' := whnf fuel' env fn
      match fn' with
      | .lam _ body => whnf fuel' env (Expr.instantiate arg 0 body)
      | .bvar _ => .app fn' arg
      | .sort _ => .app fn' arg
      | .const _ _ =>
        match reduceAppHead (whnf fuel' env) env (.app fn' arg) with
        | some reduced => whnf fuel' env reduced
        | none => .app fn' arg
      | .app _ _ =>
        match reduceAppHead (whnf fuel' env) env (.app fn' arg) with
        | some reduced => whnf fuel' env reduced
        | none => .app fn' arg
      | .forallE _ _ => .app fn' arg
      | .letE _ _ _ => .app fn' arg
      | .lit _ => .app fn' arg
      | .proj _ _ _ => .app fn' arg

/-- Return the body below exactly n syntactic lambdas. An application
    whose next binder needs reduction uses the ordinary evaluator. -/
def lambdaTail : Nat → Expr → Option Expr
  | 0, fn => some fn
  | n+1, .lam _ body => lambdaTail n body
  | _+1, .bvar _ => none
  | _+1, .sort _ => none
  | _+1, .const _ _ => none
  | _+1, .app _ _ => none
  | _+1, .forallE _ _ => none
  | _+1, .letE _ _ _ => none
  | _+1, .lit _ => none
  | _+1, .proj _ _ _ => none

/-- Arguments are in de Bruijn order, with the final argument first. -/
def batchBeta (fn : Expr) (args : List Expr) : Option Expr :=
  match lambdaTail args.length fn with
  | some body => some (Expr.instantiateMany args 0 body)
  | none => none

def serialBeta (fn : Expr) : List Expr → Option Expr
  | [] => some fn
  | arg :: rest =>
    match serialBeta fn rest with
    | none => none
    | some e =>
      match e with
      | .lam _ body => some (Expr.instantiate arg 0 body)
      | .bvar _ | .sort _ | .const _ _ | .app _ _ | .forallE _ _
      | .letE _ _ _ | .lit _ | .proj _ _ _ => none

def spineRoot : Expr → Expr
  | .app f _ => spineRoot f
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const n us => .const n us
  | .lam t b => .lam t b
  | .forallE t b => .forallE t b
  | .letE t v b => .letE t v b
  | .lit v => .lit v
  | .proj n i e => .proj n i e

/-- Reuse a reduction node only inside the current allocation frontier
    and with the same constructor and all three fields. -/
def reduceNodeHit (id next cap : Nat) (defined : Bool)
    (tag a b c seenTag seenA seenB seenC : Nat) : Bool :=
  decide (0 < id) && decide (id < next) && decide (id < cap) && defined &&
    (tag == seenTag && a == seenA && b == seenB && c == seenC)

/-- Every expression ID fits in the low 28 bits. Four further hash
bits can reject a collision before reading the candidate. A match
still requires the entire live expression to agree. -/
def rebuildHint (hash : Nat) : Nat := (hash / 4194304) % 16

def rebuildToken (hash id : Nat) : Nat := rebuildHint hash * 268435456 + id

def rebuildProbe (hash token : Nat) : Nat :=
  if token / 268435456 == rebuildHint hash then token % 268435456 else 0

/-- Two reduction candidates share a word. A collision inserts the
    newest token in the low half. The old low half becomes the fallback.
    The same live-node predicate protects both lookups. -/
def rebuildCell (current previous : Nat) : Nat := previous * 4294967296 + current

def rebuildChoice (eligible : Nat → Bool) (current previous : Nat) : Nat :=
  if eligible current then current else if eligible previous then previous else 0

def rebuildMask (limit : Nat) : Nat :=
  if limit != 0 && Nat.blt limit 262143 then limit else 524287

/-- When a stream reaches a quarter of the ordinary table size,
    use the upper bits of the same structural hash too.
    A changed mask can lose hits but never authorizes a reuse. -/
def rebuildWindow (limit frontier : Nat) : Nat :=
  if Nat.blt 262142 limit && Nat.blt 131071 frontier then 4194303 else rebuildMask limit

/-- A projection applied to a worker at a cell and a natural index. -/
def projectedAt (name field : Nat) (worker cell index : Expr) : Expr :=
  .app (.proj name field (.app worker cell)) index

/-- Abstract the head, tail and index over a closed worker and constructor.
    The reduction must return the very same worker applied to the tail
    and the predecessor. No declaration name determines the result. -/
def projectedTrial (name field succ : Nat) (worker constructor : Expr) : Expr :=
  projectedAt name field worker (.app (.app constructor (.bvar 2)) (.bvar 1))
    (.app (.const succ []) (.bvar 0))

def projectedTail (name field : Nat) (worker : Expr) : Expr :=
  projectedAt name field worker (.bvar 1) (.bvar 0)

/-- Probe only long runs of the very same registered constructor. -/
def projectedCandidate (kind index left : Nat) : Bool :=
  kind == 4 && Nat.blt 7 (index - left)

def tailShape (sameName sameField sameWorker : Bool) (head tail index : Nat) : Bool :=
  sameName && sameField && sameWorker && head == 9 && tail == 1 && index == 0

/-- A list of exposed heads can be consumed only when the corresponding
    worker equation has been checked and the literal index is positive. -/
def projectedRun (constructor : Expr) : List Expr → Expr → Expr
  | [], tail => tail
  | h :: rest, tail => .app (.app constructor h) (projectedRun constructor rest tail)

def projectedLaw (related : Expr → Expr → Prop) (name field : Nat)
    (worker constructor : Expr) : Prop :=
  ∀ x tail i, related
    (projectedAt name field worker (.app (.app constructor x) tail) (.lit (.natVal (i + 1))))
    (projectedAt name field worker tail (.lit (.natVal i)))

/-- Continue the residual application in the caller's reduction mode. -/
def projectedContinue (ordinary : Expr → Expr) (seek : Expr → Nat → Expr)
    (held : Nat) (residual : Expr) : Expr :=
  if held == 0 then ordinary residual else seek residual held

/-- A recursor spine consists of immutable cells. The same live-cell
    check used for universe arguments applies to expression IDs. -/
def ruleSpine (get : Nat → Expr) (mem : Nat → Nat × Nat)
    (steps id : Nat) (body : Expr) : Expr :=
  mkAppList body ((levelPrefix mem steps id).map get)

/-- A neutral application has a stable variable or constant head with
    no matching primitive, recursor or quotient reduction. -/
def neutralRoot (env : Env) (h : Expr) : Prop :=
  (match h with
   | .bvar _ | .const _ _ => True
   | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
   | .lit _ | .proj _ _ _ => False) ∧
  (∀ fuel, whnf fuel env h = h) ∧
  (∀ (e : Expr) (step : Expr → Expr), spineRoot e = h → reduceAppHead step env e = none)

/-- Compare universe arguments using the same conversion as sorts. -/
def listLevelEqb (xs ys : List Level) : Bool :=
  match xs with
  | [] =>
    match ys with
    | [] => true
    | _ :: _ => false
  | x :: xr =>
    match ys with
    | [] => false
    | y :: yr => Level.equivalent x y && listLevelEqb xr yr

/-- Only the registered equality constructor with no stored fields may
    participate in proof-irrelevant equality elimination. -/
def reflMajorRule (refl params motives minors indices : Nat) (rules : List RecRule) : Bool :=
  match rules with
  | [] => false
  | r :: rest =>
    match rest with
    | [] =>
      refl != 0 && params == 2 && motives == 1 && minors == 1 && indices == 1 &&
        r.ctorName == refl && r.numFields == 0
    | _ :: _ => false

/-- Canonicalize a stuck proof to reflexivity only after checking endpoints,
    both proof types and equality of the proofs themselves. The existing
    recursor rule still supplies the reduct. -/
def checkedReflMajor (infer : Expr → Option Expr) (conv : Expr → Expr → Bool)
    (refl : Nat) (u : Level) (α lhs rhs major : Expr) : Option Expr :=
  let candidate := Expr.app (.app (.const refl [u]) α) lhs
  if conv lhs rhs then
    match infer major with
    | none => none
    | some source =>
      match infer candidate with
      | none => none
      | some target =>
        if conv source target && conv major candidate then some candidate else none
  else none

/-- An applied lambda must reach weak head reduction before comparing
    the two functions in isolation. The reduction path still decides
    the equality of the full applications. -/
def immediateBeta (fn : Expr) : Bool :=
  match fn with
  | .lam _ _ => true
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .forallE _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => false

def tryApplicationCongruence (f g : Expr) (converted congruent : Bool) : Bool :=
  if converted || immediateBeta f || immediateBeta g then converted else congruent


/-- Expose one let on each side and compare the instantiated bodies
    before reducing their heads any further. -/
def compareLetBodies (compare : Expr → Expr → Bool)
    (v₁ b₁ v₂ b₂ : Expr) : Bool :=
  compare (Expr.instantiate v₁ 0 b₁) (Expr.instantiate v₂ 0 b₂)

/-- Compare equal-length prefixes of two applications without
    reducing partially applied definitions. Leaves and corresponding
    arguments require the ordinary conversion judgment. -/
def comparePrefix (same : Nat → Expr → Expr → Bool) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n+1, lhs, rhs =>
    match lhs with
    | .app f x =>
      match rhs with
      | .app g y => comparePrefix same n f g && same n x y
      | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
      | .lit _ | .proj _ _ _ => false
    | .const _ _ =>
      match rhs with
      | .const _ _ => same (n+1) lhs rhs
      | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
      | .lit _ | .proj _ _ _ => false
    | .bvar _ | .sort _ | .lam _ _ | .forallE _ _ | .letE _ _ _
    | .lit _ | .proj _ _ _ => false

/-- With different head identifiers, compare complete applications.
    Zero denotes a head without a known constant, including a lambda
    that can consume several arguments at once. -/
def wholeApplicationFirst (left right : Nat) : Bool :=
  left != right

def wholeApplicationResult (left right : Nat) (converted prefixEq normalEq : Bool) : Bool :=
  converted || (!wholeApplicationFirst left right && prefixEq) || normalEq

/-- Measure an argument only if the unfolded function can consume it.
    An absent head or a non-lambda still declines the delta trial. -/
def deltaArgumentBudget (fn : Nat) (visit : Unit → Nat) : Nat :=
  if fn == 4 then visit () else 0

/-- An application ending in a lambda may still have an ordinary
constant as its function. Only inspect the immediate function to
choose a beta redex. Zero means neither function is a lambda. -/
def betaOperand (leftFn rightFn : Nat) : Nat :=
  if leftFn == 4 then 1 else if rightFn == 4 then 2 else 0

def betaDispatch (stream : Bool) (leftFn rightFn : Nat) : Bool :=
  stream && (leftFn == 4 || rightFn == 4)

/-- Two applications of the same transparent function may differ only
in a branch that is not selected. The last argument being a lambda is
a scheduling hint. Only reductions to one live expression can match. -/
def branchProbeFuel : Nat := 32

def branchCandidate (stream : Bool) (head kind tagLeft tagRight : Nat) : Bool :=
  stream && Nat.blt 0 head && kind == 2 && tagLeft == 4 && tagRight == 4

def branchAgreement (enabled clean : Bool) (left right : Nat) : Bool :=
  enabled && clean && Nat.blt 0 left && left == right

/-- A shared recursor with precisely its parameters, motives, minors
    and indices still needs its major premise. An unequal major can
    disprove congruence without forcing either recursive branch. -/
def compareMajorFirst (stream : Bool) (kind params motives minors indices left right : Nat) :
    Bool :=
  let needed := params + motives + minors + indices
  stream && kind == 5 && left == needed && right == needed

def orderedCongruence (majorFirst functions arguments : Bool) : Bool :=
  if majorFirst then arguments && functions else functions && arguments

/-- Keep a closed stream arithmetic application folded when reducing
    its operands already exhausted this pass. Open terms always retain
    the ordinary definition. Unknown scope is treated as open. -/
def allowPrimitiveDelta (stream : Bool) (before after : Nat) : Bool :=
  !stream || before == after

def primitiveMiss (stream : Bool) (before after current opened : Nat) : Nat :=
  if allowPrimitiveDelta stream before after then opened else current

/-- A declaration-level conversion can encounter an entire nest of
    arithmetic case splits. Keep the ordinary source checker budget. -/
def headReductionBudget (stream : Bool) : Nat :=
  if stream then 2048 else 128

/-- Resume a bounded reduction only after an actual budget event and
    a changed, live root. An error or a saturated counter stops the loop. -/
def resumeHead (before after current next err : Nat) : Bool :=
  Nat.blt before after && current != next && next != 0 && err == 0

/-- When a recursor is still blocked on its major, try additional depth
    once. A second unchanged result cannot trigger a further pass. -/
def deeperHead (budget : Nat) : Nat :=
  if Nat.blt budget 8192 then 8192 else budget

def retryBlockedHead (before after current next err budget scope : Nat) : Bool :=
  scope == 1 && Nat.blt before after && current == next && next != 0 && err == 0 &&
    Nat.blt budget (deeperHead budget)

/-- Compose conversion-preserving prefixes. The last pass need not
    have reached normal form, so the caller still compares the results. -/
def headPasses (step : Nat → Nat × Bool) : Nat → Nat → Nat
  | 0, root => root
  | n+1, root =>
    let (next, again) := step root
    if again then headPasses step n next else next

/-- A failed conversion is specific to the remaining search budget.
    Successful comparisons already have a witness, so their entries are
    independent of the budget. Zero is an empty slot. -/
def conversionResultCode (budget : Nat) (success : Bool) : Nat :=
  if success then 1 else budget + 2

def conversionMemoHit (budget code : Nat) : Bool :=
  code == 1 || code == budget + 2

/-- A zero-budget descent restricts ancestor results to their
    original budgets. A saturated counter cannot certify completion. -/
def reductionTrips (n : Nat) : Nat := if Nat.blt n typeMemoBase then n+1 else n
def finishedReduction (start finish : Nat) : Bool :=
  start == finish && Nat.blt start typeMemoBase

/-- Structure eta can get stuck while inferring the neutral scrutinee.
    Its enclosing reduction may then only be reused at that depth. -/
def structureTrips (ty trips : Nat) : Nat :=
  if ty == 0 then reductionTrips trips else trips

/-- Neither an unknown proof type nor an untyped candidate may
    certify a completed head reduction. Count the failure once. -/
def proofTypeTrips (actual candidate trips : Nat) : Nat :=
  if actual == 0 || candidate == 0 then reductionTrips trips else trips

/-- Low bits hold the expression id. A complete computation has no
    high tag. A bounded prefix may only serve the same positive budget. -/
def headMemoWord (fuel result : Nat) (complete : Bool) : Nat :=
  (if complete then 0 else fuel) * typeMemoBase + result

/-- Concentrate consecutive expression identifiers in adjacent cache
    rows. The short and medium stream prefixes retain their bounds.
    Every hit still checks the complete identifier, generation and
    reduction budget. -/
def headMemoCapacity (prefixMask : Nat) : Nat :=
  if prefixMask == 0 then 1048576
  else if prefixMask == 2047 then 2048 else if prefixMask == 8191 then 8192 else 16777216

/-- Non-stream callers have only the core heap. Stream callers have a
    separate row array after the arithmetic payload. -/
def headMemoOffset (prefixMask slot core extra : Nat) : Nat :=
  (if prefixMask == 0 then core else extra) + slot * 3

def headMemoSlot (expr prefixMask : Nat) : Nat :=
  expr % headMemoCapacity prefixMask

def headMemoMatch (fuel word : Nat) : Bool :=
  word / typeMemoBase == 0 || word / typeMemoBase == fuel

/-- The names are candidates only. Before evaluating a shift, check
    both equations using free variables in the two-Nat context. -/
def shiftEquations (left : Bool) (f : Nat → Nat → Nat) : Prop :=
  (∀ x, f x 0 = x) ∧ (∀ x y, f x (y+1) =
    if left then f (2*x) y else f x y / 2)

def shiftValue (left : Bool) (x y : Nat) : Nat :=
  if left then x * 2^y else x / 2^y

/-- First shift count whose power of two exceeds every decimal input. -/
def decimalShiftLimit : Nat := 13607

/-- An unmaterialized power at a wide exponent remains the original
    application. Conversion must still compare it with the target. -/
def closedPowerResult (original computed : Nat) (closed wide : Bool) : Nat :=
  if closed && wide && computed == 0 then original else computed

/-- A targeted weak head reduction may leave one transparent constant
    folded. The target travels with the call, never with the environment.
    Its result must pass conversion on the full application. -/
def unfoldUnlessTarget (target current : Nat) (transparent : Bool) : Bool :=
  transparent && !(target != 0 && current == target)

/-- Checked theorem payloads occupy a separate column. They are
    available only to a stream caller reducing a kind-2 constant
    without an ordinary definition body. -/
def streamDeltaBody (stream : Bool) (kind value proof : Nat) : Nat :=
  if kind == 2 then
    if stream && value == 0 then proof else value
  else 0

/-- A legacy recursor can inspect a theorem application only when
    its single constructor consumes fields of a proposition. -/
def proofMajorDemand (modern : Bool) (owner minors kind prop fields : Nat) : Bool :=
  !modern && owner == 0 && minors == 1 && kind == 4 && prop == 1 && Nat.blt 0 fields

/-- Substitute universes in a checked body and reapply precisely the
    original arguments. Failure leaves the original major for iota. -/
def proofMajorSpine (id : Nat) (params : List Nat) (body : Expr) :
    Nat → Expr → Option Expr
  | 0, _ => none
  | _+1, .const name levels =>
    if name == id && levels.length == params.length then
      some (Expr.substLevels params levels body)
    else none
  | fuel+1, .app fn arg =>
    match proofMajorSpine id params body fuel fn with
    | none => none
    | some next => some (.app next arg)
  | _+1, .bvar _ | _+1, .sort _ | _+1, .lam _ _ | _+1, .forallE _ _
  | _+1, .letE _ _ _ | _+1, .lit _ | _+1, .proj _ _ _ => none

/-- After the iota step it can be useful to keep every definition
    folded while contracting the telescope of the recursor rule. -/
def seekDelta (holdAll : Bool) (target current : Nat) (transparent : Bool) : Bool :=
  !holdAll && unfoldUnlessTarget target current transparent

def seekBranch (isConstant checked : Bool) : Bool :=
  isConstant && checked

def keepWholeWHNF (target fuel generation : Nat) : Bool :=
  target == 0 && fuel != 0 && generation != 0

/-- Try opening the more recent declaration first. It may already
    mention the earlier one in its body. A miss tries the reverse. -/
def seekDirections (recent earlier : Bool) : Bool :=
  if recent then true else earlier

/-- When a recognized primitive would be opened first, search for it
    in the other term before evaluating its arguments. On a miss retain
    the original direction as a fallback. -/
def orderedSeek (primitive recent earlier : Bool) : Bool :=
  if primitive then seekDirections earlier recent else seekDirections recent earlier

def alignedConversion (head target : Nat) (converts : Bool) : Bool :=
  target != 0 && head == target && converts

/-- Once iota has selected a function application, a matching head
    permits comparison of the whole applications by ordinary conversion. -/
def selectedApplication (tag head target : Nat) (converted : Bool) : Bool :=
  (tag == 3) && alignedConversion head target converted

/-- If a projection or let reduces to the other application's head,
    compare the entire resulting application, including its arguments. -/
def seekThroughBinding (tag : Nat) (head target : Nat) (checked : Bool) : Bool :=
  (tag == 9 || tag == 6) && alignedConversion head target checked

/-- Seek the other side with this definition folded. The result must be
    a constant with the target name and definitionally equal levels. -/
def heldConstantMatch (target : Nat) (levels : List Level → Bool) (result : Expr) : Bool :=
  match result with
  | .const name us => alignedConversion name target (levels us)
  | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => false

/-- After consuming one lambda per supplied argument, prefer the
    remaining closed body before speculative congruence. All arguments
    still undergo ordinary type inference. -/
def preferBodyConversion (transparent lambda : Bool) (bodyScope : Nat) : Bool :=
  transparent && lambda && bodyScope == 1

/-- The selected binder must still be present after walking the prefix. -/
def preferAlignedBody (transparent : Bool) (supplied available scope : Nat) : Bool :=
  preferBodyConversion transparent (supplied < available) scope

/-- Direct field projections can discard every other field. Defer the
    speculative argument comparison until the projection reduces. -/
def preferProjection (transparent lambda : Bool) (bodyTag targetTag index : Nat) : Bool :=
  transparent && lambda && bodyTag == 9 && targetTag == 0 && index == 0

/-- A transparent projection may return a function. With more arguments
    than binders, compare the applied field before attempting congruence
    on the values that supplied those arguments. -/
def preferAppliedProjection (kind binders supplied body target index : Nat) : Bool :=
  Nat.blt 0 binders && Nat.blt binders supplied &&
    preferProjection (kind == 2) true body target index

/-- Defer a large argument only for a field that takes a function or
    returns an indexed result under the next binder. Ordinary binary
    operations with a fixed result keep the prefix comparison. -/
def functionProjection (field argument rest result : Nat) : Bool :=
  field == 5 && (argument == 5 || (rest == 5 && result == 3))

/-- A large composition applied to a specific point can agree with a
    bound function at another point. Only defer when every pending
    application exhausts the traversal budget, with at least one such
    application and at most one variable. -/
def largeProjectionInputs (different : Bool) (left right leftFuel rightFuel : Nat) : Bool :=
  let x := left == 3 && leftFuel == 0
  let y := right == 3 && rightFuel == 0
  different && ((x && y) || (x && right == 0) || (left == 0 && y))
/-- When just one argument to a projection is large, try the applied
    terms first if one function occurs as the penultimate argument
    of the other. Both heads must be distinct transparent definitions. -/
def distinctProjectionDefs (a b kindA kindB valueA valueB : Nat) : Bool :=
  !(a == b) && Nat.blt 0 a && Nat.blt 0 b &&
    kindA == 2 && kindB == 2 && Nat.blt 0 valueA && Nat.blt 0 valueB

def projectionUses (parentTag penultimate other : Nat) : Bool :=
  parentTag == 3 && penultimate == other

def projectionPair (dif : Bool) (x y : Nat) (defs : Bool) : Bool :=
  dif && ((x == 0 && y == 0) || ((x == 0 || y == 0) && defs))

/-- At a shared argument, two applications of the same transparent
    producer can first be compared while their definitions are folded. -/
def sameAppliedProducer (x y a b kind value : Nat) : Bool :=
  x == y && a == b && Nat.blt 0 a && kind == 2 && Nat.blt 0 value

/-- A binary projection with a result in Prop may observe only part of
    the first input. Reduce the predicate on both applied inputs first. -/
def projectedPredicate (first second result : Nat) (zero : Bool) : Bool :=
  first == 5 && second == 5 && result == 1 && zero

def predicatePriority (mode x y : Nat) (different otherwise : Bool) : Bool :=
  different && (if mode == 2 then x == 3 && y == 3 else otherwise)

/-- If two applications of a projected binary operation have the
    same or parallel arguments, try evaluating that operation before comparing
    their whole dictionary arguments. -/
def projectedOperation (first second result : Nat) : Bool :=
  first == 5 && second == 5 && result == 0

/-- An argument can itself be an operation with two shared trailing
    inputs and different implicit parameters. This only changes the
    order of conversion. -/
def parallelInput (exact applied : Bool) (a b x y u v : Nat) : Bool :=
  exact || (applied && Nat.blt 0 a && a == b && x == y && u == v)

def operationPriority (first second : Bool) : Bool := first && second

/-- The same producer can receive instance arguments assembled by the
    same projection. Try comparing both records while still folded. -/
def relatedProducerInputs (tagX tagY headX headY : Nat) : Bool :=
  tagX == 3 && tagY == 3 && Nat.blt 0 headX && headX == headY

def producerOrder (distinct related project : Bool) : Bool :=
  distinct || (!related && project)

/-- A shared instance can make congruence immediate even when the
    head constants have separate expression identifiers. -/
def differentInstances (left right lhs rhs : Nat) : Bool :=
  left == 3 && right == 3 && !(lhs == rhs)

def reduceOperationFirst (separate first second : Bool) : Bool :=
  separate && operationPriority first second

def projectedPrefixTrial (prefer congruent : Bool) : Bool :=
  !prefer && congruent

/-- Keep two applications of the same producer folded and compare
    their arguments before expanding the projected computation. -/
def deferField (projection : Bool) (left right : Nat) : Bool :=
  projection && left != right

/-- Comparing two applications of the same transparent definition
    can force fields that a projection discards. In this case the
    normalized comparison must establish the entire equality. -/
def projectBeforeInputs (left right a b kind value x y : Nat) (spines : Bool) : Bool :=
  !(left == right) ||
    (spines && !(x == y) && a == 3 && b == 3 && Nat.blt 0 left && kind == 2 && Nat.blt 0 value)

def chooseArgumentCheck (preferBody congruent normalized : Bool) : Bool :=
  (!preferBody && congruent) || normalized

/-- The two arithmetic workers differ only in their base and step.
    The exported function starts with one more unit of fuel than x. -/
def divisionBase (quotient : Bool) (x : Nat) : Nat :=
  if quotient then 0 else x

def divisionStep (quotient : Bool) (prev : Nat) : Nat :=
  if quotient then prev + 1 else prev

def divisionResult (quotient : Bool) (x y : Nat) : Nat :=
  if quotient then x / y else x % y

/-- These equations are tested with variables, including a fresh
    variable for the decreasing recursion counter. The outer guard
    compares 1 with the divisor. The inner guard compares the divisor
    with the dividend. Proof arguments are irrelevant to the result. -/
def divisionEquations (quotient : Bool) (op : Nat → Nat → Nat)
    (go : Nat → Nat → Nat → Nat) : Prop :=
  (∀ x y, op x y = if 1 ≤ y then go y (x+1) x else divisionBase quotient x) ∧
  (∀ y n x, 0 < y → x < n+1 →
    go y (n+1) x = if y ≤ x then divisionStep quotient (go y n (x-y))
      else divisionBase quotient x)

/-- The public remainder function handles zero and small dividends
    before delegating to the checked recursion. -/
def remainderEquations (op core : Nat → Nat → Nat) : Prop :=
  (∀ y, op 0 y = 0) ∧
  (∀ x y, op (x+1) y = if y ≤ x+1 then core (x+1) y else x+1)

/-- One column of little-endian subtraction with an incoming borrow.
    The caller handles a negative whole-result as truncated subtraction. -/
def decimalDifference (x y borrow : Nat) : Nat × Nat :=
  let amount := 10 + x - y - borrow
  (amount % 10, if amount < 10 then 1 else 0)

/-- Append the next most significant digit to the remainder and
    remove whole divisors. At most nine subtractions are needed. -/
def decimalDivision (remainder digit divisor : Nat) : Nat × Nat :=
  let column := decimalAppend remainder digit
  (column / divisor, column % divisor)

/-- A wide literal is positive. Expand its constructor only when a
    recursor needs to inspect it, preserving its exact predecessor. -/
def wideMajor (succId value : Nat) : Expr :=
  .app (.const succId []) (.lit (.natVal (value - 1)))

/-- Check the other weak head before opening a natural literal.
    A successor comparison passes only the two predecessor expressions
    back into conversion. Unrelated heads supply no evidence. -/
def literalConstructorCode (value tag headTag id levels zeroId succId : Nat) : Nat :=
  if value == 0 then
    if tag == 2 && id != 0 && id == zeroId && levels == 0 then 1 else 0
  else
    if tag == 3 && headTag == 2 && id != 0 && id == succId && levels == 0 then 2 else 0

def literalPredecessor (value : Nat) : Expr :=
  .lit (.natVal (value-1))

/-- Handle the two constant-size power cases before a work limit on
    materializing the full decimal expansion. -/
def smallBasePower (x y : Nat) : Option Nat :=
  if y == 0 then some 1
  else if Nat.blt x 2 then some x else none

/-- The accumulator represents acc * base^exponent modulo divisor.
    All factors are residues below the 32-bit divisor limit. -/
def residueStep (acc base exponent divisor : Nat) : Nat × Nat × Nat :=
  let next := if exponent % 2 == 1 then acc * base % divisor else acc
  (next, base * base % divisor, exponent / 2)

def residueValue (acc base exponent divisor : Nat) : Nat :=
  acc * base ^ exponent % divisor

/-- Replay the arguments outside a contracted lambda prefix in source order.
    The contraction consumes innermost applications first. -/
def spineBetaRest (fn : Expr) (used more : List Expr) : Option Expr :=
  match batchBeta fn used.reverse with
  | some body => some (mkAppList body more)
  | none => none

/-- With exactly one named head, try reducing a multi-argument
    lambda on the other side before unfolding the named expression.
    The immediate one-argument case has its own rule. -/
def trySpineBeta (stream : Bool) (smaller larger : Nat) : Bool :=
  stream && smaller == 0 && Nat.blt smaller larger

def spineBetaCandidate (tag size : Nat) : Bool :=
  tag == 4 && Nat.blt 1 size && Nat.blt size 33

def spineBetaCompare (same : Expr → Expr → Bool)
    (fn : Expr) (used extra : List Expr) (other : Expr) : Bool :=
  match spineBetaRest fn used extra with
  | none => false
  | some reduced => same reduced other


/-- Unnamed heads can be a lambda and a projection. Compare their
    complete applications before descending into prefixes whose
    arguments can refer to different binders. -/
def tryTwinSpine (stream samePrefix : Bool) (newer : Nat) : Bool :=
  stream && newer == 0 && !samePrefix

def twinOperand (input : Expr) (attempt : Option Expr) : Expr :=
  match attempt with
  | some result => result
  | none => input

def twinSpineCompare (same : Expr → Expr → Bool) (left right : Expr)
    (a b : Option Expr) (changed valid : Bool) : Bool :=
  changed && valid && same (twinOperand left a) (twinOperand right b)

/-- A transparent wrapper can be compared to a recursor directly when
    its lambda prefix exposes the same recursor, before reducing the major. -/
def recursorWrapper (kind recKind tag remaining provided expected size head target : Nat) : Bool :=
  kind == 2 && recKind == 5 && tag == 4 && Nat.blt 0 remaining &&
  provided == expected && Nat.blt 0 size && Nat.blt size 33 && head == target

def wrapperTrial (same : Expr → Expr → Bool) (value : Expr) (params : List Nat)
    (levels : List Level) (used extra : List Expr) (target : Nat) (other : Expr) : Bool :=
  spineBetaCompare (fun x y => match (getAppFnArgs x).1 with
    | .const name _ => name == target && same x y
    | .bvar _ | .sort _ | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
    | .lit _ | .proj _ _ _ => false) (Expr.substLevels params levels value) used extra other
/-- A successful recursor step already reapplies the extra arguments.
    The driver resumes on that result before entering the recursive evaluator. -/
def spineIotaRest (step : Expr → Expr) (env : Env) (e : Expr) : Option Expr :=
  reduceAppHead step env e

def spineDriveStart (kind scope held fuel args params motives minors indices : Nat) : Bool :=
  kind == 5 && scope == 1 && held == 0 && decide (96 < fuel) &&
  decide (params + motives + minors + indices + 1 < args)

def spineWork (fuel : Nat) : Nat := 8 * (fuel - 16)
def spineChild (left : Nat) : Nat := (left - 1) / 8

def driveSpine (step : Expr → Option Expr) : Nat → Expr → Expr
  | 0, root => root
  | n+1, root =>
    match step root with
    | none => root
    | some term => driveSpine step n term

end Titanium.Kernel
