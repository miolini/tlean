import Titanium.Codegen.SelfHost
import Titanium.Codegen.SelfHostParseLower
import Titanium.Codegen.SelfHostEvalLower

namespace Titanium.Metatheory

open Titanium.Codegen.SelfHost

/-- `evalSExpr` is deterministic. -/
theorem evalSExpr_deterministic (fuel : Nat) (defs : List (Nat × Nat × SExpr))
    (env : List (Nat × SVal)) (e : SExpr) (v1 v2 : SVal)
    (h1 : evalSExpr fuel defs env e = some v1)
    (h2 : evalSExpr fuel defs env e = some v2) : v1 = v2 := by
  rw [h1] at h2
  injection h2

/-- Zero fuel always halts cleanly with `none`. -/
theorem evalSExpr_zero_fuel (defs : List (Nat × Nat × SExpr))
    (env : List (Nat × SVal)) (e : SExpr) :
    evalSExpr 0 defs env e = none := rfl

/-- Addition over `SExpr.eNat` produces the exact sum. -/
theorem evalSExpr_nat_add (a b : Nat) (defs : List (Nat × Nat × SExpr))
    (env : List (Nat × SVal)) :
    evalSExpr 2 defs env (.eBin .add (.eNat a) (.eNat b)) = some (.vNat (a + b)) := rfl

/-- Let-binding binds the variable in its body. -/
theorem evalSExpr_let_var (x v : Nat) (defs : List (Nat × Nat × SExpr))
    (env : List (Nat × SVal)) :
    evalSExpr 2 defs env (.eLet x (.eNat v) (.eVar x)) = some (.vNat v) := by
  simp [evalSExpr, lookupEnv]

/-- Pattern matching on a constructor binds its payload variable. -/
theorem evalSExpr_match_ctor (tag x v : Nat) (defs : List (Nat × Nat × SExpr))
    (env : List (Nat × SVal)) :
    evalSExpr 3 defs env (.eMatch (.eCtor tag [.eNat v]) [(tag, [x], .eVar x)]) = some (.vNat v) := by
  simp [evalSExpr, mapEvalList, asVCtor?, lookupMatchArm, bindVars, lookupEnv]

/-- Field projection extracts the matching record field. -/
theorem evalSExpr_rec_proj (f v : Nat) (defs : List (Nat × Nat × SExpr))
    (env : List (Nat × SVal)) :
    evalSExpr 3 defs env (.eProj (.eRec [(f, .eNat v)]) f) = some (.vNat v) := by
  simp [evalSExpr, mapEvalFields, asVRec?, lookupEnv]

/-- Self-importing module graph is detected as cyclic. -/
theorem hasImportCycle_self_loop :
    hasImportCycle 4 [(1, [1])] [] 1 = true := rfl

/-- Valid 3-module DAG is acyclic and passes `topoOrderValid`. -/
theorem hasImportCycle_acyclic_dag :
    hasImportCycle 4 [(1, []), (2, [1]), (3, [1, 2])] [] 3 = false ∧
    topoOrderValid [(1, []), (2, [1]), (3, [1, 2])] [1, 2, 3] = true :=
  ⟨rfl, rfl⟩

/-- `auditSourceBytes` rejects `sorry`. -/
theorem auditSourceBytes_rejects_sorry :
    auditSourceBytes true [116, 32, 115, 111, 114, 114, 121] = false := rfl

/-- `auditSourceBytes` rejects `unsafe`. -/
theorem auditSourceBytes_rejects_unsafe :
    auditSourceBytes false [117, 110, 115, 97, 102, 101, 32, 120] = false := rfl

/-- `auditSourceBytes` rejects UTF-8 Unicode em-dash (`U+2014`). -/
theorem auditSourceBytes_rejects_emdash :
    auditSourceBytes false [97, 0xE2, 0x80, 0x94, 98] = false := rfl

/-- `auditSourceBytes` rejects absolute user-home host paths. -/
theorem auditSourceBytes_rejects_users_path :
    auditSourceBytes false [47, 85, 115, 101, 114, 115, 47, 120] = false := rfl

/-- `auditSourceBytes` accepts clean source (`def x : Nat := 1`). -/
theorem auditSourceBytes_accepts_clean :
    auditSourceBytes true [100, 101, 102, 32, 120, 32, 58, 32, 78, 97, 116, 32, 58, 61, 32, 49] = true := rfl

/-- `shHashBytes` separates distinct audit keywords (`sorry` vs `unsafe`). -/
theorem shHashBytes_deterministic_distinct :
    Titanium.Codegen.shHashBytes [115, 111, 114, 114, 121] ≠
      Titanium.Codegen.shHashBytes [117, 110, 115, 97, 102, 101] := by
  decide

/-- `selfHostParseLowerFuncs` exports `tlean_audit_project` and `tlean_sh_load_module`. -/
theorem selfHostParseLowerFuncs_contains_audit_project :
    let names := Titanium.Codegen.selfHostParseLowerFuncs.map (·.name)
    ("tlean_audit_project" ∈ names) ∧ ("tlean_sh_load_module" ∈ names) := by
  decide

/-- `selfHostEvalLowerFuncs` exports `tlean_self_host` and `tlean_run_lean_file`. -/
theorem selfHostEvalLowerFuncs_contains_self_host :
    let names := Titanium.Codegen.selfHostEvalLowerFuncs.map (·.name)
    ("tlean_self_host" ∈ names) ∧ ("tlean_run_lean_file" ∈ names) := by
  decide

end Titanium.Metatheory
