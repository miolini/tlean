# TitaniumLEAN (TLEAN)

**TitaniumLEAN (TLEAN)** (CLI: `tlean`) is a spec-driven drop-in replacement for Official Lean 4 (`lean`). Every kernel rule, frontend pass, and runtime state machine is formally specified in Lean 4 (`specs/lean/`) and TLA+ (`specs/tla/`), and auto-generated exclusively to MLIR / LLVM IR with zero hand-written C, C++, Rust, Python, `.ll`, or `.mlir` code.

## Quick Start

```bash
make build    # Build native binary (build/tlean) from Lean 4 + TLA+ specs via LLVM 23
make audit    # Run Lean 4 Audit.lean, full verification, and --self-test
make verify   # Run Gates 0-7d (Lean 4, IronTLA, LLVM 23, differential suites)
```

### CLI Usage (`build/tlean`)

```bash
./build/tlean <file.lean>                  # Type-check a .lean source file
./build/tlean --stdin                      # Type-check .lean source from stdin
./build/tlean -q -DwarningAsError=true <file.lean>
./build/tlean --check-export <file|->      # Check lean4export stream
./build/tlean --audit-project <dir>        # Native multi-file spec & Law 2/4/7 audit
./build/tlean --sha256 <file|->            # Native FIPS 180-4 SHA-256
./build/tlean --self-test                  # Built-in kernel self-test
./build/tlean -V | --features | --help     # Version, feature flags, and usage
```

Exit codes: `0` = valid/accepted, `1` = kernel or audit rejected, `2` = usage or I/O error.

## How It Works

- **Lean 4 Specs (`specs/lean/`)**: Formalize universe levels, De Bruijn expressions, WHNF/definitional equality, inductives, quotients, surface syntax, and the typed MLIR emitter. `Audit.lean` enforces 0 axioms in `Kernel/`, `Frontend/`, and pure `Codegen/`, and bans `sorry`, `admit`, `unsafe`, `partial`, and custom axioms.
- **TLA+ Specs (`specs/tla/`)**: Model arena/RC lifecycles, parallel checking, export checking, and self-hosting safety. Checked exclusively with [IronTLA](https://github.com/miolini/irontla) (`irontla`; Java TLC is forbidden), with anti-vacuity state counts and negative mutants.
- **Deterministic LLVM / MLIR 23 (`generated/` -> `build/`)**: All `.mlir` and `.ll` files are deterministically generated with `Spec-SHA256` provenance headers, verified by `mlir-opt` and `opt -passes=verify`, and never committed to git (`git ls-files '*.ll' '*.mlir'` is always empty).
- **Differential Testing (`tests/`)**: Positive and adversarial negative suites compare `build/tlean` against Official Lean 4 (`v4.37.0-rc2`).

## Current Status

| Layer | Verified Result |
| :--- | :--- |
| `[PROVED: Lean 4]` | `lake build` (`94` jobs, `0` warnings); `Audit.lean`: `315` Kernel (`0` axioms), `306` Frontend (`0` axioms), `221` Metatheory, `588` Codegen lowering (`0` axioms), `77` stdlib-boundary (`0` unsafe). |
| `[MODEL-CHECKED: IronTLA]` | `IronTLA 0.18.0`: `7/7` specs (`KernelEnvLifecycle`, `ParallelTypeChecker`, `InductiveKernelSafety`, `ExprArenaSafety`, `ExportCheckerSafety`, `NativeKernelSafety`, `SelfHostSafety`) + `7` mutants caught. |
| `[VERIFIED-IR: LLVM 23]` | Deterministic `generated/tlean_kernel.mlir` with `16` `Spec-SHA256` provenance headers, verified by `mlir-opt --verify-diagnostics`, `mlir-translate`, `opt -passes=verify`, and `clang -O2 -Wno-override-module -Werror`. |
| `[DIFF-TESTED: Lean 4]` | Positive and adversarial negative suites across `.export` (including live Official Lean 4 triple-oracle parity), `.lean` (`tlean <file.lean>` and `--stdin`), `.tebc`, `.tkbc`, `--sha256`, and `--audit-project`. |

- **Supported now**: Full 9-constructor Lean 4 kernel (`beta`/`delta`/`zeta`/`iota`/`quot`/`.proj`/`Nat`-lit, proof irrelevance, struct eta, strict positivity, universe polymorphism), `lean4export` checker, core `.lean` surface checker, and native `--audit-project`.
- **In progress**: Stage-2 bit-for-bit self-hosting (`tlean` compiling itself without `lean`) and extended `.lean` surface/tactic parity.

## Requirements

- **Official Lean 4**: `leanprover/lean4:v4.37.0-rc2` (`lean`, `lake`) for Stage-0 proof and emitter validation.
- **IronTLA**: `irontla` (`${IRONTLA:-irontla}`) for TLA+ model checking.
- **LLVM / MLIR 23**: `mlir-opt`, `mlir-translate`, `opt`, `llc`, `clang` (`${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}` or `PATH`).

## Documentation

- [`AGENTS.md`](AGENTS.md) - Spec-driven constitution, 8-step verification gate, and prohibitions
- [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md) - Staged TCB, axiom policy, and community audit checklist
- [`docs/TRACEABILITY.md`](docs/TRACEABILITY.md) - Specification-to-IR traceability matrix
- [`docs/LESSONS_LEARNED.md`](docs/LESSONS_LEARNED.md) - Root-cause and mechanized-prevention log
- [`CHANGELOG.md`](CHANGELOG.md) | [`CONTRIBUTING.md`](CONTRIBUTING.md) | [`SECURITY.md`](SECURITY.md) | [`PROGRESS.md`](PROGRESS.md) | [`LICENSE`](LICENSE)
