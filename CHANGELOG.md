# Changelog

All notable changes to TitaniumLEAN (**TLEAN**) are documented in this file.
For detailed per-task verification logs, see [`PROGRESS.md`](PROGRESS.md).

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
