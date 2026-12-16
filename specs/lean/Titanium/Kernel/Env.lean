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

/-- Bounded kernel environment storing validated declarations. -/
structure Env where
  decls : List Decl
  capacity : Nat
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
