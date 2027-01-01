namespace Titanium.Kernel.V2

/-- Declaration kind tags in the immutable v2 Environment DAG. -/
inductive DeclKind where
  | axiomDecl : DeclKind
  | defDecl : DeclKind
  | thmDecl : DeclKind
  | indDecl : DeclKind
  | ctorDecl : DeclKind
  | recDecl : DeclKind
  | quotDecl : DeclKind
  deriving BEq, DecidableEq, Repr

/-- A single work-queue item for lock-free parallel declaration checking.
    `maxDep` bounds all constant IDs referenced by `cid` (`maxDep < cid` for acyclic DAG). -/
structure WorkItem where
  cid : Nat
  kind : DeclKind
  maxDep : Nat
  deriving BEq, DecidableEq, Repr

/-- Immutable environment DAG frozen before parallel worker launch. -/
structure EnvDag where
  numDecls : Nat
  items : List WorkItem
  deriving Repr

/-- Check whether every work item in `items` has strictly smaller dependencies and valid `cid`. -/
def dagItemsWellFormed (numDecls : Nat) (items : List WorkItem) : Bool :=
  match items with
  | [] => true
  | it :: rest =>
    (it.maxDep < it.cid) && (it.cid < numDecls) && dagItemsWellFormed numDecls rest

/-- Acyclic topological DAG check for an immutable `EnvDag`. -/
def dagWellFormed (dag : EnvDag) : Bool :=
  dagItemsWellFormed dag.numDecls dag.items

/-- Per-worker QTT 1-graded linear scratch arena descriptor. -/
structure WorkerSlot where
  workerId : Nat
  scratchBase : Nat
  scratchCap : Nat
  deriving BEq, DecidableEq, Repr

/-- Multi-core parallel worker pool configuration. -/
structure WorkerPlan where
  numWorkers : Nat
  scratchStride : Nat
  slots : List WorkerSlot
  deriving Repr

/-- Check membership in a `List Nat`. -/
def v2NatContains (xs : List Nat) (x : Nat) : Bool :=
  match xs with
  | [] => false
  | y :: rest => if y == x then true else v2NatContains rest x

/-- Check pairwise distinctness of a `List Nat`. -/
def v2NatNoDup (xs : List Nat) : Bool :=
  match xs with
  | [] => true
  | y :: rest => !v2NatContains rest y && v2NatNoDup rest

/-- Check that every worker slot occupies its exclusive disjoint scratch range
    `[workerId * stride, (workerId + 1) * stride)`. -/
def slotsDisjointGo (stride : Nat) (slots : List WorkerSlot) : Bool :=
  match slots with
  | [] => true
  | s :: rest =>
    (s.scratchBase == s.workerId * stride) &&
    (s.scratchCap == stride) &&
    slotsDisjointGo stride rest

/-- Full non-aliasing check for a `WorkerPlan`. -/
def workerPlanValid (plan : WorkerPlan) : Bool :=
  (0 < plan.scratchStride) &&
  v2NatNoDup (plan.slots.map (fun (s : WorkerSlot) => s.workerId)) &&
  slotsDisjointGo plan.scratchStride plan.slots

/-- Binary verdict for checking a declaration or a parallel batch. -/
inductive CheckVerdict where
  | accept : CheckVerdict
  | reject : CheckVerdict
  deriving BEq, DecidableEq, Repr

/-- Associative, commutative, reject-absorbing verdict combiner. -/
def combineVerdict (a b : CheckVerdict) : CheckVerdict :=
  match a with
  | .accept => b
  | .reject => .reject

/-- Combine a list of worker verdicts (atomic abort-on-failure). -/
def combineAll (vs : List CheckVerdict) : CheckVerdict :=
  match vs with
  | [] => .accept
  | v :: rest => combineVerdict v (combineAll rest)

/-- Sequential reference checker over a work-item list. -/
def checkSequential (checkOne : WorkItem → CheckVerdict) (items : List WorkItem) : CheckVerdict :=
  match items with
  | [] => .accept
  | it :: rest => combineVerdict (checkOne it) (checkSequential checkOne rest)

/-- Parallel checker over disjoint worker shards (representing atomic work-stealing claims). -/
def checkParallel (checkOne : WorkItem → CheckVerdict) (shards : List (List WorkItem)) : CheckVerdict :=
  combineAll (shards.map (fun (s : List WorkItem) => checkSequential checkOne s))

/-- Linear scratch address for worker `workerId` at local offset `off`. -/
def workerScratchAddr (stride workerId off : Nat) : Nat :=
  workerId * stride + off

/-- Prefix slice of an immutable `Env` (`Env[0..bound-1]`) for read-only dependency checking. -/
def envPrefix (env : List Nat) (bound : Nat) : List Nat :=
  env.take bound

end Titanium.Kernel.V2
