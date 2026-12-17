# Changelog

All notable changes to TitaniumLEAN (**TLEAN**) are documented in this file.
For detailed per-task verification logs, see [`PROGRESS.md`](PROGRESS.md).

## [4.0.0] - 2026-12-17

### Added & Verified
- **Riemann Proof Syntax Parity & Parser Progress Guards (Task 96)**:
  - Model-checked `ParserNoNonAdvancingLoop` in `ElaboratorSafety.tla` (`5,241` distinct / `19,544` generated states, depth `17` + mutant caught).
  - Added bare `∀` binders, `¬∃`/`¬∀` prefix chaining, unary `-`, `show ... from ...`, dotted field/method projection (`e.field`, `e.method`), `open scoped`, `variable (...)`, and `noncomputable section` (`riemann_syntax_parity.lean`, `bad_riemann_syntax.lean`).
- **True `.olean` v2/v4 Compacted-Region Deserializer & Transitive Imports (Task 97)**:
  - Model-checked `OleanLoaderSafety.tla` (`514` distinct / `33,924` generated states, depth `15` + mutant caught) and proved `olean_inspect_minimal_v2` / `olean_inspect_rejects_bad_magic` / `olean_inspect_axiom_const` in `OleanSoundness.lean`.
  - Implemented full v2/v4 compacted-region deserialization (`Name`, `Level`, `Expr`, `ConstantInfo`, recursor rules), transitive `ModuleData.imports` resolution, `O(1)` symbol hash table (`OFF_S_SYM_HT`), DAG memoization (`OFF_S_OL_MEMO_*`), `--inspect-olean`, and `--verify-olean-kernel`.
- **Mathlib-Grade Tactic Engine (Task 98)**:
  - Added `SCID 44..55` (`Exists.elim`, `Classical.{em,byContradiction}`, `congr`, `Eq.trans`, `Nat.{le_refl,le_trans,lt_irrefl,add_comm,add_assoc,add_zero,zero_add}`) and constructive `asNot?` (`0` axioms).
  - Added `obtain`, `rcases`, `unfold`, `show`, `rw/simp at h`, `by_cases`, `by_contra`, `push_neg`, `subst`, `congr`, `specialize`, `clear`, `exfalso`, `norm_num`, `omega`, `linarith`, and `ring`, plus Pi/MVar type stopping in `@tlean_surf_parse_app` (`mathlib_tactics_suite.lean`, `bad_mathlib_tactics.lean`).
- **Exact-Size `.olean` I/O & `data/riemann_proof` Verification (Task 99)**:
  - Replaced `calloc(33554432, 1)` with exact-size `fseek`/`ftell`/`malloc` via `@tlean_olean_file_size`, enabling fast live `import Mathlib.Init` (`0.523s`) and `--verify-olean-kernel` on `RiemannZeta.olean`, `DirichletContinuation.olean`, `DirichletCharacter/Basic.olean`, and `Complex/Basic.olean`, plus `riemann_proof_kernel_check.lean` and `bad_riemann_proof.lean`.
- **`v4.0.0` Release Polish & Clean-Room Self-Hosting (Task 100)**:
  - Bumped `tlean` version to `4.0.0`, codified Lesson 20 in `docs/LESSONS_LEARNED.md`, and verified clean-room `make clean && make verify` (Gates 0-8, `Stage 1 == Stage 2 == Stage 3`) and `DESTDIR` `make install`.

## [3.0.0] - 2026-12-17

### Added & Verified
- **Native `.olean` Validator & Module Imports (Task 90)**:
  - Added `--check-olean <file.olean>` (`OleanLoaderSafety.tla`: `22` distinct states + mutant caught) and transitive `import` resolution (`-I <dir>`, cycle detection, `.olean` fallback).
- **UTF-8 Unicode Math Lexer, Extended Syntax, & Parametric `.proj` Typing (Task 91)**:
  - Added UTF-8 Unicode operators (`∀`, `∃`, `→`, `↦`, `↔`, `¬`, `∧`, `∨`, `≠`, `≤`, `≥`, `×`, `⟨`, `⟩`, `λ`, `·`, `ℕ`), `lemma`/`abbrev`/`open ... in`, `⟨a, b⟩`, `.1`/`.2`, and parametric `.proj` type inference.
- **Implicit Arguments, MVar Unification, `_` Holes, `@f`, & Typeclasses (Task 92)**:
  - Added `ElaboratorSafety.tla` (`1747` distinct states + mutant caught), `{x}`/`[x]`/`[T]` binders, `_`, `@f`, `(e : T)`, first-order unification (`unifyExpr`, occurs-check, `NoMVarEscapesToKernel`), and `class`/`instance` resolution.
- **Expanded `by` Tactic Engine (Task 93)**:
  - Added `have`, `let`, `constructor`, `left`/`right`, `use`/`exists`, `refine ?_`, `trivial`, `contradiction`, `cases`, `rw`/`←`, `simp`, `ext`, and multi-`intro`, plus `Not`, `Eq.{symm,subst}`, and `funext`.
- **Mathlib-Scale Kernel Arenas, DAG Memoization, General `#REC` Iota, & Live Riemann/Mathlib Slices (Task 94)**:
  - Scaled `KernelLower.lean` to `2M` expr/pool slots and `256K` const/level slots (`K_HEAP_WORDS = 27262976`), added `OFF_E_TY_CACHE` closed-expression DAG memoization (`NativeKernelSafety.tla`: `14580` distinct / `59293` total states, depth `15`), added general `#REC` registration & iota reduction (`@tlean_k_reg_rec`, `@tlean_k_reduce_rec`), and fixed `tlean_k_u_norm` (`max(succ, succ)` & `imax(x, succ y)`).
  - Verified live `MyBool.rec` triple-oracle parity, 30k-node/5k-const $2^{35}$ DAG stress test, and live `data/riemann_proof` `Batteries.Logic` `.export` + Mathlib `.olean` checks.

## [2.0.0] - 2026-12-17

### Added & Verified
- **Full Native Self-Hosting (`SelfHostParseLower.lean`, `SelfHostEvalLower.lean`, `SelfHostSafety.tla`, `SelfHostSoundness.lean`)**:
  - Added `--self-host <root> <out.mlir>` and `--run <file.lean>` in native MLIR/LLVM 23 with 0 axioms on `selfHostEvalLowerFuncs` and `selfHostParseLowerFuncs`.
  - Added `make stage2` (`build/tlean_stage2`) and Gate 8 in `tests/run_diff_tests.sh`: strips `lean`/`lake`/`elan` from `PATH`, verifies bit-for-bit `Stage 1 == Stage 2 == Stage 3` MLIR SHA-256 parity, runs a live source-mutation anti-quine check on `Level.lean`, and tests `build/tlean_stage2` across `--self-test`, `--audit-project`, `--run`, and `.lean` fixtures.
  - Model-checked `SelfHostSafety.tla` (`65` total states, `34` distinct states > 1) + `SelfHostSafety_Mutant.tla`.
- **Public Lean 4 Surface Feature Parity (`Frontend/Surface.lean`, `SurfaceLower.lean`, `SurfaceParseLower.lean`, `KernelLower.lean`, `SurfaceSoundness.lean`)**:
  - Added `namespace`/`end`/`section`/`open`/`private`/`protected` declarations, `Bool` (`true`, `false`, `Bool.rec` iota-reduction in both `Reduce.lean` and `KernelLower.lean`) + `if ... then ... else ...`, and `by` tactic mode (`rfl`, `exact`, `assumption`, `intro`, `apply` including newline-separated tactic blocks).
  - Verified triple-oracle parity (`Official Lean 4 v4.37.0-rc2`, `Frontend.checkLeanSource`, `./build/tlean`, `./build/tlean_stage2`) on `tests/positive/surface_parity.lean` and `tests/negative/bad_tactic_and_if.lean` (`9/9` `.lean` parity checks in `Main.lean`, `335` Frontend declarations at `0` axioms, `698` Codegen lowering declarations at `0` axioms).

## [1.0.0] - 2026-12-17

### Added & Verified
- **Modular Heap-Backed Native Kernel (`specs/lean/Titanium/Codegen/KernelLower.lean`, `specs/tla/NativeKernelSafety.tla`)**:
  - Replaced bounded fixed-depth export tables with a unified `calloc`-backed 64-bit kernel heap arena (`@tlean_k_*`, 20 MLIR functions): arbitrary-depth `u_subst`/`e_lift`/`e_inst`, full `whnf` (beta/delta/zeta/iota/`Quot.lift`/`Proj`/`Nat.succ`/`Nat.add` folding), `is_def_eq` (with proof irrelevance and structure eta), `infer_type`, `check_ind` (strict positivity + recursor/iota rules), and `MLIR.lean` heap ops + `whileStmts` (`CodegenKernelSoundness.lean`, `204` Metatheory declarations).
  - Model-checked `NativeKernelSafety.tla` (`3,888` distinct / `15,445` generated / depth `12`) + `NativeKernelSafety_Mutant.tla`.
- **Full Native `.export` Checker (`specs/lean/Titanium/Codegen/ExportLower.lean`)**:
  - Lowered `@tlean_check_export_full_stream` onto the heap-backed kernel, supporting arbitrary-arity `#UP`/`#AX`/`#DEF`/`#EC`/`#IND`, `#EJ`, `#EN`, `#QUOT`, and `#EV`, verified against `41/41` parity checks in `Main.lean` (`19` valid + `25` negative fixtures + triple-oracle `live_export_oracle.lean`).
- **Native `.lean` Surface Compiler & Drop-In CLI Parity (`Frontend/Surface.lean`, `SurfaceLower.lean`, `SurfaceParseLower.lean`, `Lower.lean`)**:
  - Added constructive `0`-axiom `.lean` surface lexer, parser, and elaborator (`Frontend/Surface.lean`, `306` Frontend declarations at `0` axioms, `SurfaceSoundness.lean`) lowered to native MLIR (`SurfaceLower.lean` + `SurfaceParseLower.lean`).
  - Upgraded `build/tlean` CLI to `1.0.0` drop-in parity: `<file.lean>`, `--stdin`, `-V`/`--short-version`, `--features`, `-q`/`--quiet`, `--stats`, `-D...`, passing `7/7` native `.lean` differential tests against Official Lean 4 `v4.37.0-rc2`.

## [0.3.0] - 2026-12-17

### Added & Verified
- **Full 9-Constructor Kernel `Expr` Parity (`specs/lean/Titanium/Kernel/`)**:
  - Added `Literal` (`natVal`, `strVal` with constructive 0-axiom `Literal.eqb`), `.lit`, and `.proj` to `Expr.lean`; added `StructInfo`, `natTypeName`, `stringTypeName`, `addStructChecked`, and `findStruct` to `Env.lean`; added projection reduction & `Nat` literal unfolding in `Reduce.lean`; and added `.lit`/`.proj` inference, `Prop`-structure projection guard, and structure eta in `TypeCheck.lean`.
  - Proved 6 new soundness theorems in `ReduceSoundness.lean` (`315` Kernel declarations at `0` axioms).
- **Full `lean4export` Spec & Native MLIR/LLVM 23 Parity (`Frontend/Export.lean`, `Lower.lean`)**:
  - Extended `Frontend/Export.lean` (`20` declarations at `0` axioms) and `ExportSoundness.lean` with `#UP`, universe-polymorphic `#AX`/`#DEF`/`#EC`, `#IND` (strict positivity + `StructInfo`), `#EJ`, `#EN`, and `Nat`/`String` `#NS` detection.
  - Extended `Lower.lean` (`0.3.0`, 9 new `memref<4097xi64>` tables), `ExportCheckerSafety.tla` (`668` distinct / `1,834` generated / depth `7` + mutant), and `CodegenExportSoundness.lean` (10 new theorems, `184` Metatheory declarations) with `#UP`, polymorphic `#AX`/`#DEF`/`#EC`, 1-step delta aliases, `#IND` (`0..2` ctors, negativity guard, forward `#EC`), `#EJ` (bounds + `Prop`-struct guard), and `#EN` (`Nat` literals).
- **Triple-Oracle Live Parity & Expanded Suite (`tests/`)**:
  - Added `tlean-emit --check-export-spec` in `Main.lean` and verified triple-oracle parity (`Official Lean 4` vs. `tlean-emit --check-export-spec` vs. `build/tlean --check-export`) on live Lean 4 `v4.37.0-rc2` declarations (`myUnivAx`, `myUnivMaxAx`, `myUnivImaxAx`, `myUnivSortId`, `myUnivInst`, `myAliasProp`, `myAliasP`, `myAliasFn`, `myAliasId`, `MyEmpty`, `MyUnit`, `MyBool`, `MyPair`, `MyAndProp`, `myPairFst`, `myAndLeft`, `myNat42`).
  - Added 9 `.export` fixtures (`35/35` spec-vs-native parity checks, `15` positive + `23` adversarial negative `.export` tests).

## [0.2.0] - 2026-12-17

### Added & Hardened
- **CLI Hardening & Stdin Piping (`specs/lean/Titanium/Codegen/Lower.lean`)**:
  - Added `@tlean_check_export_stdin` and `-` stdin piping for `--check-export`, `--check-tebc`, and `--check-tkbc`.
  - Removed all legacy positional-`argc` trapdoors (`argc = 4..11`), added explicit `--internal-diff <mode>`, added clear error diagnostics (`[tlean] error: ...`), and enforced `Usage:` + exit `2` on bare `tlean` or any invalid arguments.
  - Added `ferror` I/O check and non-empty `past_l0 == 1` header check so POSIX directories return `2` (`cannot open file`) and empty files return `1` (`export: empty input`), backed by `parseExportChars_rejectEmpty` in `ExportSoundness.lean`.
- **Multi-Binder Curried Lambdas & Polymorphic Dependent Identity**:
  - Extended native `--check-export` with `#EV 1`, curried 2-binder lambdas (`LamPi2`, `OpenLamBv1`, `def_m3`), and polymorphic dependent identity `(A : Sort u) -> A -> A` (`OpenDepArrow`, `OpenDepIdLam`, `DepIdLam`, `def_m4`), backed by 5 new Lean 4 proofs in `CodegenExportSoundness.lean` (`163` Metatheory declarations) and `ExportCheckerSafety.tla` (`348` distinct states + mutant caught).
  - Extended `tests/positive/live_export_oracle.lean` with `myK`, `mySecond`, `myPolyId`, and `myPolyIdProp`, plus 8 new robustness fixtures under `tests/export/` (`26/26` spec-vs-native parity checks in `Main.lean`).
- **Portable Build & Hardened CI (`Makefile`, `tests/run_diff_tests.sh`, `.github/workflows/ci.yml`)**:
  - Added portable `LLVM_BIN` auto-detection across macOS Homebrew, `/usr/local/opt/llvm/bin`, `/usr/lib/llvm-23/bin`, and `PATH`.
  - Hardened GitHub Actions CI with strict LLVM 23 tool checks and staged `DESTDIR` `make install` verification.

## [0.1.0] - 2026-12-17

### Added
- **Verified Lean 4 Kernel & Metatheory (`specs/lean/Titanium/Kernel/`, `Metatheory/`)**:
  - Universe levels (`Level.lean`), De Bruijn expressions & substitution (`Expr.lean`), environment & definitional unfolding (`Env.lean`), WHNF & iota/quot/defeq reduction (`Reduce.lean`), bidirectional type checker (`TypeCheck.lean`), inductive positivity & recursor rules (`Inductive.lean`), bytecode VM (`Bytecode.lean`), and bounded `ExprArena` checker (`ExprArena.lean`).
  - Constructive soundness & codegen preservation theorems across `Metatheory/` (`276` Kernel declarations at `0` axioms, `157` Metatheory declarations, `12` Frontend declarations at `0` axioms).
  - Automated namespace-wide `Titanium/Audit.lean` enforcing axiom allowlists and 0-`unsafe` policy on `lake build`.
- **TLA+ Concurrency & Memory Specs (`specs/tla/`)**:
  - `KernelEnvLifecycle.tla`, `ParallelTypeChecker.tla`, `InductiveKernelSafety.tla`, `ExprArenaSafety.tla`, and `ExportCheckerSafety.tla`, each paired with a `*_Mutant.tla` negative check verified with `IronTLA 0.18.0`.
- **Typed MLIR Codegen & Native CLI (`specs/lean/Titanium/Codegen/`, `build/tlean`)**:
  - Deterministic MLIR emitter (`tlean-emit`) with `Spec-SHA256` provenance headers, lowered via LLVM 23 (`mlir-opt`, `mlir-translate`, `opt`, `llc`, `clang`) to `build/tlean` with zero hand-written `.ll`/`.mlir` or C/C++/Rust runtime code.
  - CLI UX (`--help`/`-h`, `--version`/`-v`, `--self-test`, strict exit `2` on invalid args), `--check-tkbc`, `--check-tebc`, and native 4,096-slot `--check-export` supporting `#QUOT` and full `lean4export` (`0.1.0` / `3.0.0`) checking.
- **Verification & Build Infrastructure**:
  - `Makefile` (`all`, `build`, `verify`, `test`, `audit`, `install`, `clean`), Apache-2.0 `LICENSE`, GitHub Actions CI (`.github/workflows/ci.yml`), and `tests/run_diff_tests.sh` including a live Official Lean 4 `v4.37.0-rc2` export round-trip oracle (`tests/positive/live_export_oracle.lean`).
