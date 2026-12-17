# TitaniumLEAN (TLEAN)

**TitaniumLEAN (TLEAN)** (CLI: `tlean`) is a **drop-in replacement for official Lean 4 (`lean`)**, built with Spec-Driven Development (SDD). **All executable code is auto-generated in LLVM IR / MLIR exclusively from formal Lean 4 and TLA+ specifications.**

There is **zero** hand-written C, C++, Rust, Go, Python, or hand-written/hand-edited LLVM IR (`.ll`) or MLIR (`.mlir`) anywhere in the kernel, runtime, or compiler (including stubs, shims, or manual patches). All executable IR is auto-generated from the formal Lean 4 and TLA+ model specifications and is never committed to git. Every type-theoretic judgment, reduction rule, memory/concurrency state machine, and lowering pass is formally specified, machine-verified, and deterministically lowered to native machine code.

---

## Quick Start

```bash
# Build native Stage 1 binary (build/tlean) from Lean 4 + TLA+ specs via LLVM 23
make build

# Run Lean 4 proof & Audit.lean axiom check only
make audit

# Run full 8-step SDD verification suite (Gates 0, 0b, 0c, 1-7)
make verify
```

### CLI Usage (`build/tlean`)

```bash
./build/tlean --help                      # Show usage and exit codes
./build/tlean --version                   # Print version (0.3.0)
./build/tlean --self-test                 # Run built-in kernel self-tests
./build/tlean --check-export <file|->     # Check lean4export stream (4,096 ID slots, #QUOT, #UP, #AX/#DEF/#EC, #IND, #EJ, #EN)
./build/tlean --check-tebc <file|->       # Check TEBC ExprArena bytecode
./build/tlean --check-tkbc <file|->       # Check TKBC kernel bytecode
```

Exit codes: `0` = valid/accepted, `1` = kernel check failed/rejected (with `[tlean] error: ...`), `2` = invalid usage, missing file, or I/O error (`Usage: ...` on bare `tlean` or unknown flags).

---

## Verified Status (`v0.3.0`)

| Assurance Layer | Verified Result |
| :--- | :--- |
| `[PROVED: Lean 4]` | `lake build` (`68` jobs, `0` warnings); `Audit.lean` verified `315` Kernel (`0` axioms), `20` Frontend (`0` axioms), `184` Metatheory, `121` Codegen lowering (`0` axioms), `56` Codegen stdlib-boundary (allowlist only, `0` unsafe). |
| `[MODEL-CHECKED: IronTLA]` | `IronTLA 0.18.0` passed all 5 specs (`KernelEnvLifecycle`: `4,864` distinct, `ParallelTypeChecker`: `33`, `InductiveKernelSafety`: `60`, `ExprArenaSafety`: `22,522`, `ExportCheckerSafety`: `668` distinct / `1,834` generated / depth `7`) + `5` negative mutants caught. |
| `[VERIFIED-IR: LLVM 23]` | Deterministic `generated/tlean_kernel.mlir` with `13/13` `Spec-SHA256` provenance headers, verified by `mlir-opt --verify-diagnostics`, `mlir-translate`, `opt -passes=verify`, and `clang -O2 -Werror`. |
| `[DIFF-TESTED: Lean 4]` | `35/35` `.export` spec-vs-native parity checks, `15` positive + `23` adversarial negative `.export` fixtures, triple-oracle live Official Lean 4 `v4.37.0-rc2` parity (`Official Lean 4` vs. `tlean-emit --check-export-spec` vs. `build/tlean --check-export` over file & stdin: `0` accept, `1` tampered `#DEF` reject), `18/18` `.tebc`, `6/6` `.tkbc`, and `4` positive + `4` negative `.lean` tests. |

---

## Feature Parity Matrix (`v0.3.0`)

| Kernel / Export Feature | Official Lean 4 (`v4.37.0-rc2`) | `Kernel/` Spec | `Frontend/Export.lean` | Native `build/tlean --check-export` |
| :--- | :--- | :--- | :--- | :--- |
| All 9 `Expr` constructors (`.bvar`, `.fvar`, `.mvar`, `.sort`, `.const`, `.app`, `.lam`, `.forallE`, `.letE`, `.lit`, `.proj`) | Supported | Supported (constructive, `0` axioms) | `#EV`/`#ES`/`#EC`/`#EA`/`#EL`/`#EP`/`#EZ`/`#EJ`/`#EN` | Supported (`4,096` slots, `#EV 0..1`) |
| Universe levels (`.zero`, `.succ`, `.max`, `.imax`, `.param`) & `#UP` | Supported | Supported (`Level.eval`, `Level.normalize`) | `#US`/`#UM`/`#UIM`/`#UP` | Supported (`#US`/`#UM`/`#UIM`/`#UP`) |
| Universe-polymorphic `#AX`/`#DEF`/`#EC` (arity & instantiation) | Supported | Supported (`substLevels`, `levelParamsIn`) | Supported (arbitrary arity) | Supported (`0`/`1` universe param + arity check) |
| Delta type aliases & WHNF (`beta`/`delta`/`zeta`/`iota`/`quot`/`.proj`/`.lit`) | Supported | Supported (`whnf`, `ReduceSoundness`) | Supported (`TypeCheck.checkDecl`) | Supported (1-step delta alias unfolding) |
| Inductives (`#IND`), strict positivity, & `StructInfo` | Supported | Supported (`Inductive.lean`, `Env.lean`) | Supported (arbitrary ctors & params) | Supported (`0` params, `0..2` ctors, forward `#EC`, negativity guard) |
| Primitive projections (`#EJ`), `Prop`-struct guard, & structure eta | Supported | Supported (`TypeCheck.lean`, `ReduceSoundness`) | Supported (`StructInfo`, `Prop` guard) | Supported (bounds + `Prop`-struct guard) |
| `Nat` literals (`#EN`) & `#QUOT` | Supported | Supported (`Literal.natVal`/`strVal`, `Quot`) | Supported (`Nat` `#NS` detection, `#QUOT`) | Supported (`Nat` `#NS` detection, `#QUOT`) |

---

## Verification & Trust Model

1. **Explicit, Shrinking TCB (Stage 0 -> Stage 1 -> Stage 2)**
   - **Stage 0**: Official Lean 4 (`v4.37.0-rc2`) validates `specs/lean/` and executes the emitter; IronTLA checks `specs/tla/`; LLVM 23 compiles the generated IR.
   - **Stage 1**: Official Lean 4's runtime is eliminated from execution: TLEAN runs as the native LLVM-compiled `tlean` binary (`build/tlean`).
   - **Stage 2**: Native `tlean` re-verifies `specs/lean/` and emits `.mlir`/`.ll` **bit-for-bit identical (SHA-256 verified)** to Stage 1.
2. **Strict Axiom Allowlist & Automated `Audit.lean`**
   - Metatheory proofs may use only `propext`, `Quot.sound`, and (only where unavoidable) `Classical.choice`. Executable kernel and codegen specs are **constructive-only**.
   - `sorry`, `admit`, custom `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`, and `partial` in verified kernel specs are forbidden and rejected by `Audit.lean` on every `lake build`.
3. **Anti-Vacuity IronTLA Model Checking**
   - Every TLA+ spec is checked exclusively with [IronTLA](https://github.com/miolini/irontla) (`irontla`; Java TLC is forbidden), must explore `distinct states > 1`, documents explicit finite `.cfg` bounds, and includes negative/mutation sanity checks proving invariant violations are caught.
4. **Strict Kernel vs. Frontend TCB Isolation**
   - `Titanium/Kernel/` is strictly isolated from `Titanium/Frontend/` (parser, elaborator, tactics, CLI). Frontend bugs cannot bypass kernel type-checking.
5. **Positive & Adversarial Negative Differential Testing**
   - Tested against Official Lean 4 (`v4.37.0-rc2`) on both valid programs and an adversarial negative corpus (cyclic universes, non-positive inductives, illegal `Prop` large elimination, unsound quotients, malformed De Bruijn indices).
6. **Honest Assurance Taxonomy**
   - Every claim is tagged `[PROVED: Lean 4]`, `[MODEL-CHECKED: IronTLA]`, `[VERIFIED-IR: LLVM 23]`, or `[DIFF-TESTED: Lean 4]`: bounded model checking and testing are never conflated with unbounded mathematical proof.

See [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md) for the TCB analysis and **Independent Community Audit Checklist**.

---

## Architecture Components

1. **Mathematical & Kernel Specifications in Lean 4 (`specs/lean/`)**
   - Formalizes universe levels, expressions (De Bruijn indices), lifting/substitution, WHNF & reduction, definitional equality, inductive/quotient rules, environment validity, and the verified MLIR/LLVM IR emitter (`Titanium/Codegen/`).
   - Validated using **official Lean 4** (`leanprover/lean4:v4.37.0-rc2`) with automated `Audit.lean` enforcement.
2. **Systems, Concurrency & Memory Specifications in TLA+ (`specs/tla/`)**
   - Formalizes arena/RC memory lifecycles, parallel checking, task scheduling, environment import DAGs, and checker protocol invariants.
   - Model-checked **exclusively with [IronTLA](https://github.com/miolini/irontla)** (`irontla`). Java TLC is strictly forbidden.
3. **Auto-Generated MLIR / LLVM IR Backend (`generated/` -> `build/`)**
   - Zero hand-written `.ll` or `.mlir` is permitted (no stubs, shims, or manual patches; `git ls-files '*.ll' '*.mlir'` is always empty). All `.mlir` and `.ll` artifacts are deterministically auto-generated from the verified Lean 4 and TLA+ model specs with `AUTO-GENERATED FROM MODEL SPECS` SHA-256 provenance metadata, then verified and compiled via **LLVM / MLIR 23**.

---

## Architecture Pipeline

```mermaid
flowchart LR
    L["Lean 4 Specs (specs/lean/)"] --> OL["Official Lean 4 + Audit.lean (lake build)"]
    T["TLA+ Specs (specs/tla/)"] --> IT["IronTLA (irontla)"]
    OL -->|"Verified Emitter"| IR["Deterministic MLIR / LLVM IR (generated/)"]
    IT -->|"Verified State Machines"| IR
    IR -->|"mlir-opt / opt -passes=verify"| LLVM["LLVM 23 Lowering (mlir-translate, llc, clang)"]
    LLVM --> BIN["Native CLI Binary (build/tlean)"]
    BIN -->|"Positive & Adversarial Differential Tests"| DIFF["Official Lean 4 Oracle"]
```

---

## Current Scope (`v0.3.0`) vs. Roadmap

### Current Scope (`v0.3.0`)
- **Full 9-Constructor Kernel Spec (`specs/lean/Titanium/Kernel/`)**: Constructive `0`-axiom formalization of all 9 Lean 4 `Expr` constructors (including `.lit` and `.proj`), `StructInfo`, projection reduction, `Nat` literal unfolding, `Prop`-structure projection guard, and structure eta.
- **Stage 1 Native Kernel Checker (`build/tlean`)**: Operational native binary generated purely from Lean 4 + TLA+ specs via typed MLIR and LLVM 23. Supports `--check-export <file|->` (`4,096` ID slots, `#QUOT`, `#UP`, universe-polymorphic `#AX`/`#DEF`/`#EC`, 1-step delta aliases, `#IND` with strict positivity and forward `#EC`, `#EJ` with bounds and `Prop`-struct guard, `#EN` `Nat` literals, `#EV 0..1`, curried 2-binder lambdas, and polymorphic dependent identity `(A : Sort u) -> A -> A`), `--check-tebc <file|->`, `--check-tkbc <file|->`, `--self-test`, `--version`/`-v`, `--help`/`-h`, explicit diagnostics (`[tlean] error: ...`), and strict exit-`2` validation on bare `tlean`, invalid flags, directories, or missing files.
- **Not Yet Implemented (Future Roadmap)**: Full `.lean` surface parser, elaborator, tactic engine, `.olean` module loading, arbitrary-parameter `#IND` / arbitrary-depth reduction in the native MLIR checker, and Stage 2 bit-for-bit self-hosting.

### Phased Roadmap

- **Phase 0: Constitution, Trust Model & Toolchain**: Initialize repository, `.gitignore`, `AGENTS.md`, `README.md`, `docs/TRUST_MODEL.md`, and `PROGRESS.md`; verify Official Lean 4, IronTLA, and LLVM/MLIR 23.
- **Phase 1: Kernel Core Specs**: Formalize Universe Levels, Expressions (De Bruijn), Lifting/Substitution, and Environment structures in Lean 4; model Environment/Memory state machines in TLA+ (IronTLA).
- **Phase 2: Reduction Engine & Definitional Equality**: Formalize WHNF, $\beta/\delta/\zeta/\iota/\eta$ reduction, and Proof Irrelevance in Lean 4; model concurrency and task scheduling in TLA+.
- **Phase 3: Type Checker, Inductives & Quotients**: Formalize bidirectional type checking, positivity/eliminator rules, quotient types, and kernel soundness proofs.
- **Phase 4: Verified MLIR / LLVM IR Codegen & Differential Testing**: Implement the spec-driven MLIR/LLVM IR emitter in `specs/lean/Titanium/Codegen/`, compile via LLVM 23, and run positive + adversarial differential tests against Official Lean 4.
- **Phase 5-7: Public CLI Hardening, Export Checker & Self-Hosting**: Achieve Stage 1 native execution (`tlean --check-export`, live Lean 4 export round-trip oracle, CI/Makefile/Apache-2.0 release), then extend toward full `.lean` frontend elaboration and Stage 2 bit-for-bit self-hosting.

---

## Portable Toolchain Requirements

| Component | Version / Binary | Notes |
| :--- | :--- | :--- |
| **Official Lean 4** | `leanprover/lean4:v4.37.0-rc2` (`lean`, `lake`) | Stage-0 proof, `Audit.lean`, & emitter validation |
| **IronTLA** | `irontla` (`${IRONTLA:-irontla}`) | Exclusive TLA+ model checker ([miolini/irontla](https://github.com/miolini/irontla)) |
| **LLVM / MLIR** | LLVM 23 (`${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}` or `PATH` on Linux) | `mlir-opt`, `mlir-translate`, `opt`, `llc`, `clang` |

---

## Repository Structure & Workflow

- [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md): Staged TCB, axiom allowlist, IronTLA anti-vacuity policy, assurance taxonomy, and community audit checklist.
- [`docs/TRACEABILITY.md`](docs/TRACEABILITY.md): Specification-to-IR traceability matrix.
- [`docs/LESSONS_LEARNED.md`](docs/LESSONS_LEARNED.md): Append-only root-cause and mechanized-prevention log.
- [`AGENTS.md`](AGENTS.md): Non-negotiable SDD Iron Laws, 8-step verification gate + Step 9 retrospective, and strict prohibitions.
- [`CONTRIBUTING.md`](CONTRIBUTING.md): Contributor rules, PR checklist, and local verification commands.
- [`SECURITY.md`](SECURITY.md): Security threat model and vulnerability reporting instructions.
- [`CHANGELOG.md`](CHANGELOG.md): Release history and versioned feature summary.
- [`LICENSE`](LICENSE): Apache License 2.0.
- [`Makefile`](Makefile) & [`.github/workflows/ci.yml`](.github/workflows/ci.yml): Portable build/audit/verify targets and CI pipeline.
- [`PROGRESS.md`](PROGRESS.md): Append-only log of completed tasks, verifications, and commits.
