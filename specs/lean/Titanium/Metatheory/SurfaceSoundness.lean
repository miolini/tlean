import Titanium.Frontend.Surface

set_option maxRecDepth 4096

namespace Titanium.Metatheory

open Titanium.Kernel
open Titanium.Frontend

private def sBytes (s : List Nat) : List Nat := s

/-- Empty source returns the constructive `preludeEnv` without errors. -/
theorem surface_prelude_valid :
    checkLeanSourceDetailed [] = .ok preludeEnv := rfl

/-- Constructive kernel gating: any accepted source passes `tokenizeBytes`, `parseTokens`, and `checkSDecls`. -/
theorem surface_kernel_gating (bs : List Nat) (env' : Env)
    (h : checkLeanSourceDetailed bs = .ok env') :
    ∃ ts ds, tokenizeBytes bs = some ts ∧ parseTokens ts = some ds ∧
      checkSDecls initElabSt ds = .ok env' := by
  unfold checkLeanSourceDetailed at h
  cases htok : tokenizeBytes bs with
  | none => rw [htok] at h; cases h
  | some ts =>
    rw [htok] at h
    dsimp only at h
    cases hpar : parseTokens ts with
    | none => rw [hpar] at h; cases h
    | some ds =>
      rw [hpar] at h
      exact ⟨ts, ds, rfl, hpar, h⟩

/-- Valid `def idNat (x : Nat) : Nat := x` is accepted by `checkLeanSource`. -/
theorem surface_accepts_valid_decl :
    checkLeanSource
      [100, 101, 102, 32, 105, 100, 78, 97, 116, 32, 40, 120, 32, 58, 32, 78, 97, 116, 41, 32, 58, 32, 78, 97, 116, 32, 58, 61, 32, 120] = true := rfl

/-- Non-strictly-positive inductive `inductive Bad : Type where | mk : (Bad -> Prop) -> Bad` is rejected. -/
theorem surface_rejects_bad_positivity :
    checkLeanSource
      [105, 110, 100, 117, 99, 116, 105, 118, 101, 32, 66, 97, 100, 32, 58, 32, 84, 121, 112, 101, 32, 119, 104, 101, 114, 101, 32, 124, 32, 109, 107, 32, 58, 32, 40, 66, 97, 100, 32, 45, 62, 32, 80, 114, 111, 112, 41, 32, 45, 62, 32, 66, 97, 100] = false := rfl

/-- Duplicate definition `def a : Nat := 1\ndef a : Nat := 2` is rejected. -/
theorem surface_rejects_dup_def :
    checkLeanSource
      [100, 101, 102, 32, 97, 32, 58, 32, 78, 97, 116, 32, 58, 61, 32, 49, 10, 100, 101, 102, 32, 97, 32, 58, 32, 78, 97, 116, 32, 58, 61, 32, 50] = false := rfl

/-- Ill-typed application `def bad := Prop Prop` is rejected. -/
theorem surface_rejects_ill_typed_app :
    checkLeanSource
      [100, 101, 102, 32, 98, 97, 100, 32, 58, 61, 32, 80, 114, 111, 112, 32, 80, 114, 111, 112] = false := rfl

/-- Illegal large elimination `theorem bad (h : True \/ False) : Nat := Or.elim h (fun _ => 1) (fun _ => 0)` is rejected. -/
theorem surface_rejects_prop_large_elim :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 98, 97, 100, 32, 40, 104, 32, 58, 32, 84, 114, 117, 101, 32, 92, 47, 32, 70, 97, 108, 115, 101, 41, 32, 58, 32, 78, 97, 116, 32, 58, 61, 32, 79, 114, 46, 101, 108, 105, 109, 32, 104, 32, 40, 102, 117, 110, 32, 95, 32, 61, 62, 32, 49, 41, 32, 40, 102, 117, 110, 32, 95, 32, 61, 62, 32, 48, 41] = false := rfl

/-- `if true then 1 else 2 = 1` proved via `by rfl` is accepted by `checkLeanSource`. -/
theorem surface_accepts_if_and_tactics :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 116, 32, 58, 32, 40, 105, 102, 32, 116, 114, 117, 101, 32, 116, 104, 101, 110, 32, 49, 32, 101, 108, 115, 101, 32, 50, 41, 32, 61, 32, 49, 32, 58, 61, 32, 98, 121, 32, 114, 102, 108] = true := rfl

/-- `theorem b : 0 = 1 := by rfl` is rejected by `checkLeanSource`. -/
theorem surface_rejects_bad_rfl_tactic :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 98, 32, 58, 32, 48, 32, 61, 32, 49, 32, 58, 61, 32, 98, 121, 32, 114, 102, 108] = false := rfl

/-- Multi-module `checkLeanProject` accepts `Main` importing `Lib` and using `Lib`'s `def`. -/
theorem surface_project_accepts_import :
    checkLeanProject
      [ ([76, 105, 98], [100, 101, 102, 32, 120, 32, 58, 32, 78, 97, 116, 32, 58, 61, 32, 52, 50])
      , ([77, 97, 105, 110], [105, 109, 112, 111, 114, 116, 32, 76, 105, 98, 10, 116, 104, 101, 111, 114, 101, 109, 32, 116, 32, 58, 32, 120, 32, 61, 32, 52, 50, 32, 58, 61, 32, 98, 121, 32, 114, 102, 108])
      ] [77, 97, 105, 110] = true := rfl

/-- Multi-module `checkLeanProject` rejects mutual import cycles `A` <-> `B`. -/
theorem surface_project_rejects_cycle :
    checkLeanProject
      [ ([65], [105, 109, 112, 111, 114, 116, 32, 66])
      , ([66], [105, 109, 112, 111, 114, 116, 32, 65])
      ] [65] = false := rfl

/-- Multi-module `checkLeanProject` rejects missing imported modules. -/
theorem surface_project_rejects_missing_import :
    checkLeanProject
      [ ([77, 97, 105, 110], [105, 109, 112, 111, 114, 116, 32, 77, 105, 115, 115])
      ] [77, 97, 105, 110] = false := rfl

/-- `checkLeanSource` accepts Unicode `∀`, `∃`, `λ`, `↦`, `⟨a, b⟩`, `ℕ`, and `lemma`. -/
theorem surface_accepts_unicode_and_extended_syntax :
    checkLeanSource
      [108, 101, 109, 109, 97, 32, 117, 95, 97, 108, 108, 32, 58, 32, 226, 136, 128, 32, 40, 120, 32, 58, 32, 226, 132, 149, 41, 44, 32, 120, 32, 61, 32, 120, 32, 58, 61, 32, 206, 187, 32, 95, 32, 226, 134, 166, 32, 114, 102, 108, 10, 116, 104, 101, 111, 114, 101, 109, 32, 117, 95, 101, 120, 32, 58, 32, 226, 136, 131, 32, 40, 120, 32, 58, 32, 226, 132, 149, 41, 44, 32, 120, 32, 61, 32, 48, 32, 58, 61, 32, 226, 159, 168, 48, 44, 32, 114, 102, 108, 226, 159, 169] = true := rfl

/-- `checkLeanSource` rejects ill-typed Unicode inequality `theorem bad : 0 ≠ 0 := rfl`. -/
theorem surface_rejects_bad_unicode_ne :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 98, 97, 100, 32, 58, 32, 48, 32, 226, 137, 160, 32, 48, 32, 58, 61, 32, 114, 102, 108] = false := rfl

/-- `checkLeanSource` accepts implicit arguments `{α : Type}`, `class`, `instance`, and typeclass resolution. -/
theorem surface_accepts_implicits_and_typeclasses :
    checkLeanSource
      [100, 101, 102, 32, 109, 121, 73, 100, 32, 123, 206, 177, 32, 58, 32, 84, 121, 112, 101, 125, 32, 40, 120, 32, 58, 32, 206, 177, 41, 32, 58, 32, 206, 177, 32, 58, 61, 32, 120, 10, 99, 108, 97, 115, 115, 32, 77, 121, 73, 110, 104, 32, 40, 206, 177, 32, 58, 32, 84, 121, 112, 101, 41, 32, 119, 104, 101, 114, 101, 10, 32, 32, 118, 97, 108, 32, 58, 32, 206, 177, 10, 105, 110, 115, 116, 97, 110, 99, 101, 32, 58, 32, 77, 121, 73, 110, 104, 32, 78, 97, 116, 32, 119, 104, 101, 114, 101, 10, 32, 32, 118, 97, 108, 32, 58, 61, 32, 48, 10, 100, 101, 102, 32, 102, 32, 58, 32, 78, 97, 116, 32, 58, 61, 32, 109, 121, 73, 100, 32, 77, 121, 73, 110, 104, 46, 118, 97, 108] = true := rfl

/-- `checkLeanSource` rejects missing typeclass instances. -/
theorem surface_rejects_missing_instance :
    checkLeanSource
      [99, 108, 97, 115, 115, 32, 77, 121, 73, 110, 104, 32, 40, 206, 177, 32, 58, 32, 84, 121, 112, 101, 41, 32, 119, 104, 101, 114, 101, 10, 32, 32, 118, 97, 108, 32, 58, 32, 206, 177, 10, 35, 99, 104, 101, 99, 107, 32, 40, 77, 121, 73, 110, 104, 46, 118, 97, 108, 32, 58, 32, 78, 97, 116, 41] = false := rfl

/-- `checkLeanSource` rejects implicit unification type mismatches. -/
theorem surface_rejects_unification_mismatch :
    checkLeanSource
      [100, 101, 102, 32, 109, 121, 73, 100, 32, 123, 206, 177, 32, 58, 32, 84, 121, 112, 101, 125, 32, 40, 120, 32, 58, 32, 206, 177, 41, 32, 58, 32, 206, 177, 32, 58, 61, 32, 120, 10, 35, 99, 104, 101, 99, 107, 32, 40, 109, 121, 73, 100, 32, 52, 50, 32, 58, 32, 83, 116, 114, 105, 110, 103, 41] = false := rfl

/-- `checkLeanSource` accepts expanded `by` tactic (`rw [h]`). -/
theorem surface_accepts_expanded_tactics :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 116, 32, 40, 97, 32, 98, 32, 58, 32, 78, 97, 116, 41, 32, 40, 104, 32, 58, 32, 97, 32, 61, 32, 98, 41, 32, 58, 32, 97, 32, 61, 32, 98, 32, 58, 61, 32, 98, 121, 32, 114, 119, 32, 91, 104, 93] = true := rfl

/-- `checkLeanSource` rejects `rw` when the rewritten goal does not match the remaining proof. -/
theorem surface_rejects_bad_rw_tactic :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 98, 97, 100, 95, 114, 119, 32, 40, 97, 32, 98, 32, 58, 32, 78, 97, 116, 41, 32, 40, 104, 32, 58, 32, 97, 32, 61, 32, 98, 41, 32, 40, 80, 32, 58, 32, 78, 97, 116, 32, 45, 62, 32, 80, 114, 111, 112, 41, 32, 40, 104, 112, 32, 58, 32, 80, 32, 97, 41, 32, 58, 32, 80, 32, 97, 32, 58, 61, 32, 98, 121, 32, 114, 119, 32, 91, 104, 93, 59, 32, 101, 120, 97, 99, 116, 32, 104, 112] = false := rfl

/-- `checkLeanSource` rejects `cases` on a conjunction when given an `inl` arm instead of `intro`. -/
theorem surface_rejects_bad_cases_tactic :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 98, 97, 100, 95, 99, 115, 32, 40, 65, 32, 66, 32, 58, 32, 80, 114, 111, 112, 41, 32, 40, 104, 32, 58, 32, 65, 32, 47, 92, 32, 66, 41, 32, 58, 32, 65, 32, 58, 61, 32, 98, 121, 32, 99, 97, 115, 101, 115, 32, 104, 32, 119, 105, 116, 104, 32, 124, 32, 105, 110, 108, 32, 97, 32, 61, 62, 32, 101, 120, 97, 99, 116, 32, 97] = false := rfl

/-- `checkLeanSource` accepts bare `∀ s : Nat, ∀ n : Nat, ...`, `show ... from ...`, and dotted `h.symm`. -/
theorem surface_accepts_riemann_syntax :
    checkLeanSource
      [100, 101, 102, 32, 102, 32, 58, 32, 80, 114, 111, 112, 32, 58, 61, 32, 226, 136, 128, 32, 115, 32, 58, 32, 78, 97, 116, 44, 32, 226, 136, 128, 32, 110, 32, 58, 32, 78, 97, 116, 44, 32, 115, 32, 61, 32, 110, 10, 116, 104, 101, 111, 114, 101, 109, 32, 103, 32, 40, 80, 32, 58, 32, 80, 114, 111, 112, 41, 32, 40, 97, 32, 98, 32, 58, 32, 80, 41, 32, 40, 104, 32, 58, 32, 97, 32, 61, 32, 98, 41, 32, 58, 32, 98, 32, 61, 32, 97, 32, 58, 61, 32, 115, 104, 111, 119, 32, 98, 32, 61, 32, 97, 32, 102, 114, 111, 109, 32, 104, 46, 115, 121, 109, 109] = true := rfl

/-- `checkLeanSource` accepts `rw [...] at h` and `omega`. -/
theorem surface_accepts_mathlib_tactics :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 116, 49, 32, 40, 97, 32, 98, 32, 58, 32, 78, 97, 116, 41, 32, 40, 104, 32, 58, 32, 97, 32, 61, 32, 98, 41, 32, 40, 80, 32, 58, 32, 78, 97, 116, 32, 45, 62, 32, 80, 114, 111, 112, 41, 32, 40, 104, 112, 32, 58, 32, 80, 32, 97, 41, 32, 58, 32, 80, 32, 98, 32, 58, 61, 32, 98, 121, 32, 114, 119, 32, 91, 104, 93, 32, 97, 116, 32, 104, 112, 59, 32, 101, 120, 97, 99, 116, 32, 104, 112, 10, 116, 104, 101, 111, 114, 101, 109, 32, 116, 50, 32, 58, 32, 50, 32, 43, 32, 50, 32, 61, 32, 52, 32, 58, 61, 32, 98, 121, 32, 111, 109, 101, 103, 97] = true := rfl

/-- `checkLeanSource` rejects false `omega` (`2 + 2 = 5`) and using a `clear`ed hypothesis. -/
theorem surface_rejects_bad_clear_and_omega :
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 98, 97, 100, 32, 58, 32, 50, 32, 43, 32, 50, 32, 61, 32, 53, 32, 58, 61, 32, 98, 121, 32, 111, 109, 101, 103, 97] = false ∧
    checkLeanSource
      [116, 104, 101, 111, 114, 101, 109, 32, 98, 97, 100, 95, 99, 108, 32, 40, 80, 32, 58, 32, 80, 114, 111, 112, 41, 32, 40, 104, 32, 58, 32, 80, 41, 32, 58, 32, 80, 32, 58, 61, 32, 98, 121, 32, 99, 108, 101, 97, 114, 32, 104, 59, 32, 101, 120, 97, 99, 116, 32, 104] = false := ⟨rfl, rfl⟩

/-- `checkLeanSource` accepts polymorphic `Add` with Unicode `ℝ` type alias. -/
theorem surface_accepts_polymorphic_riemann_ops :
    checkLeanSource
      [97, 120, 105, 111, 109, 32, 82, 101, 97, 108, 32, 58, 32, 84, 121, 112, 101, 10, 97, 120, 105, 111, 109, 32, 105, 110, 115, 116, 65, 100, 100, 82, 101, 97, 108, 32, 58, 32, 65, 100, 100, 32, 82, 101, 97, 108, 10, 105, 110, 115, 116, 97, 110, 99, 101, 32, 58, 32, 65, 100, 100, 32, 82, 101, 97, 108, 32, 58, 61, 32, 105, 110, 115, 116, 65, 100, 100, 82, 101, 97, 108, 10, 100, 101, 102, 32, 102, 32, 40, 120, 32, 121, 32, 58, 32, 226, 132, 157, 41, 32, 58, 32, 226, 132, 157, 32, 58, 61, 32, 120, 32, 43, 32, 121] = true := rfl

/-- `checkLeanSource` rejects polymorphic `+` on `ℂ` when no `Add Complex` instance exists. -/
theorem surface_rejects_missing_add_instance :
    checkLeanSource
      [97, 120, 105, 111, 109, 32, 67, 111, 109, 112, 108, 101, 120, 32, 58, 32, 84, 121, 112, 101, 10, 100, 101, 102, 32, 98, 97, 100, 32, 40, 120, 32, 121, 32, 58, 32, 226, 132, 130, 41, 32, 58, 32, 226, 132, 130, 32, 58, 61, 32, 120, 32, 43, 32, 121] = false := rfl

/-- The CLI tests success, quiet mode and rejection before reporting I/O errors. -/
theorem cliInputPathLowering (status : Nat) (quiet hasFile : Bool) (path : List Nat)
    (valid : status = 0 ∨ status = 1 ∨ status = 2) :
    cliInputPath status quiet hasFile path =
      (if Nat.beq status 0 then (0, none)
       else if quiet then (status, none)
       else if Nat.beq status 1 then (1, none)
       else if hasFile then (2, some path)
       else (2, none)) := by
  rcases valid with rfl | rfl | rfl <;> cases quiet <;> cases hasFile <;> rfl

theorem cliInputPathVerbatim (path : List Nat) :
    cliInputPath 2 false true path = (2, some path) := rfl

theorem cliInputPathStatus (status : Nat) (quiet hasFile : Bool) (path : List Nat) :
    (cliInputPath status quiet hasFile path).1 = status := rfl

end Titanium.Metatheory
