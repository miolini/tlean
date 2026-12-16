import Titanium.Kernel.Expr

namespace Titanium.Kernel

/-- A kernel declaration with unique identifier, universe parameters, type, deps, and optional body. -/
structure Decl where
  name : Nat
  levelParams : List Nat := []
  type : Expr
  deps : List Nat
  value : Option Expr := none
  deriving BEq, Repr

/-- Kernel iota-reduction rule for a recursor on a specific constructor. -/
structure RecRule where
  ctorName : Nat
  numFields : Nat
  rhs : Expr
  deriving BEq, Repr

/-- Kernel metadata for an inductive recursor. -/
structure RecInfo where
  name : Nat
  indName : Nat
  levelParams : List Nat := []
  numParams : Nat
  numMotives : Nat
  numMinors : Nat
  numIndices : Nat
  rules : List RecRule
  isPropInd : Bool
  canLargeElim : Bool
  deriving BEq, Repr

/-- Bounded kernel environment storing validated declarations, recursors, and quotient names. -/
structure Env where
  decls : List Decl
  capacity : Nat
  recs : List RecInfo := []
  quotLiftName : Option Nat := none
  quotMkName : Option Nat := none
  deriving Repr

namespace Env

/-- Return true iff `name` is already registered in `env`. -/
def contains (env : Env) (name : Nat) : Bool :=
  env.decls.any (fun d => d.name == name)

/-- Look up a declaration by `name` in `env`. -/
def find (env : Env) (name : Nat) : Option Decl :=
  let rec go : List Decl → Option Decl
    | [] => none
    | d :: rest => if d.name == name then some d else go rest
  go env.decls

/-- Look up a recursor by `name` in `env` (0 axioms). -/
def findRec (env : Env) (name : Nat) : Option RecInfo :=
  let rec go : List RecInfo → Option RecInfo
    | [] => none
    | r :: rest => if r.name == name then some r else go rest
  go env.recs

/-- Register a recursor in `env` after checking duplicates, inductive existence, and unique level params (0 axioms). -/
def addRecChecked (env : Env) (r : RecInfo) : Except String Env :=
  match env.findRec r.name with
  | some _ => .error "duplicate recursor"
  | none =>
    if !env.contains r.indName then
      .error "unknown inductive for recursor"
    else if !Level.natListUnique r.levelParams then
      .error "duplicate recursor universe parameter"
    else
      .ok { env with recs := r :: env.recs }

/-- Add a declaration to `env`, rejecting duplicates, self-cycles, missing deps, or overflow. -/
def addDecl (env : Env) (d : Decl) : Except String Env :=
  if env.contains d.name then
    .error "duplicate declaration"
  else if d.deps.contains d.name then
    .error "self-cyclic dependency"
  else if !(d.deps.all (fun dep => env.contains dep)) then
    .error "missing dependency"
  else if env.decls.length >= env.capacity then
    .error "environment capacity exceeded"
  else
    .ok { env with decls := d :: env.decls }

end Env

end Titanium.Kernel
