# TitaniumLEAN (TLEAN) Trust Model & Community Audit Specification (`docs/TRUST_MODEL.md`)

> **Goal**: Make every trust assumption in TitaniumLEAN (TLEAN / `tlean`), a drop-in replacement for official Lean 4 (`lean`), explicit, minimal, machine-checkable, and independently reproducible by any member of the Lean and formal-methods community.

---

## 1. Trusted Computing Base (TCB) by Bootstrap Stage

TitaniumLEAN shrinks its Trusted Computing Base across three explicit bootstrap stages:

| Stage | What Is in the TCB | What Is Eliminated |
| :--- | :--- | :--- |
| **Stage 0 (Bootstrap)** | Official Lean 4 (`leanprover/lean4:v4.37.0-rc2`) kernel + runtime (validates specs and runs the Stage-0 emitter), IronTLA (`irontla`), LLVM/MLIR 23 (`mlir-opt`, `mlir-translate`, `opt`, `llc`, `clang`), host OS/linker/hardware | Hand-written kernel/runtime source code (zero hand-written C/C++/Rust/Go/Python/`.ll`/`.mlir`) |
| **Stage 1 (Native Kernel)** | Official Lean 4 kernel (for Stage-0 spec/proof validation), IronTLA (`irontla`), LLVM/MLIR 23 lowering & codegen, host OS/linker/hardware | Official Lean 4 runtime is removed from execution; TLEAN runs as the native LLVM-compiled `tlean` binary (`build/tlean`) |
| **Stage 2 (Self-Hosting & Diverse Double-Compiling)** | Stage-1 `tlean` binary's verified kernel, IronTLA (`irontla`), LLVM/MLIR 23, host OS/linker/hardware | Official Lean 4 is removed from the self-hosting loop; native `tlean` verifies `specs/lean/` and emits `.mlir`/`.ll` **bit-for-bit identical (SHA-256 verified)** to Stage 1 |

---

## 2. Strict Lean 4 Axiom & Construct Policy

To prevent silent unsoundness or hidden trust assumptions in `specs/lean/`:

1. **Allowed Axioms in Metatheory Proofs (`specs/lean/Titanium/Metatheory/`, etc.)**:
   - **ONLY** `propext`, `Quot.sound`, and (only where non-constructive mathematics is unavoidable) `Classical.choice`.
2. **Allowed Axioms in Executable Kernel Specs, Frontend & Codegen (`specs/lean/Titanium/Kernel/`, `Titanium/Frontend/`, `Titanium/Codegen/`)**:
   - **Constructive only (0 axioms)**: `Titanium.Kernel.*`, `Titanium.Frontend.*`, and all pure MLIR AST / lowering definitions in `Titanium.Codegen.*` **MUST** have zero axioms (**NO** `Classical.choice`, **NO** `noncomputable`).
   - **Explicit Codegen Stdlib Boundary**: Only the explicit stdlib `String`/`IO`/evaluator boundary enumerated in `Audit.lean` (`codegenStdlibBoundary`: `sha256*`, `printModule`, `emitKernelMLIR`, `buildKernelModule`, `lookupFunc`, `evalOps*`, `evalFunc*`) may use `[propext, Quot.sound, Classical.choice]`.
3. **Strictly Forbidden Anywhere in `specs/lean/`**:
   - `sorry`, `admit`, `sorryAx`
   - Custom `axiom` declarations
   - `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`
   - `unsafe`, `@[implemented_by ...]`, `@[extern ...]`
   - `dbg_trace`
   - `partial` inside verified kernel specifications
4. **Automated Enforcement (`Audit.lean`)**:
   - `specs/lean/Titanium/Audit.lean` **MUST** be built on every `lake build` and dynamically scan the entire `Titanium.*` namespace (default-deny on unknown sub-namespaces) to mechanically assert that every declaration satisfies the axiom allowlist and 0-`unsafe` policy.

---

## 3. TLA+ / IronTLA Anti-Vacuity & Soundness Policy

TLA+ specifications (`specs/tla/`) govern state machines, concurrency, arena/RC memory lifecycles, environment import DAGs, and checker protocol safety/liveness.

1. **Exclusive Model Checker**: All TLA+ specs are model-checked **exclusively with IronTLA (`irontla`)**. Java TLC (`tla2tools.jar`) is strictly forbidden.
2. **Anti-Vacuity Requirement**: Every model-checking run **MUST** verify non-trivial state-space exploration (`distinct states > 1`). Trivial or vacuously true specs are rejected.
3. **Recorded Metrics**: Every IronTLA run logged in `PROGRESS.md` **MUST** record:
   - `irontla` version/commit
   - Exact `.tla` and `.cfg` files checked
   - Distinct states, total states, and diameter
4. **Explicit Finite Bounds**: Any finite bounds (e.g., max threads, max universe depth, max arena slots) **MUST** be explicitly documented in the `.cfg` file and in `docs/TRACEABILITY.md`.
5. **Negative / Mutation Sanity Checks**: Every TLA+ spec **MUST** include at least one negative or mutation sanity check demonstrating that an injected invariant violation or deadlock is actually caught by `irontla`.
6. **IR Traceability**: Every TLA+ action and invariant **MUST** map to generated IR state transitions or runtime assertions in `docs/TRACEABILITY.md`.

---

## 4. Assurance Taxonomy (Honest Claim Discipline)

All claims in documentation, commit messages, and `PROGRESS.md` **MUST** use exact, honest tags and **NEVER** conflate bounded model checking or differential testing with unbounded mathematical proof:

- `[PROVED: Lean 4]`: Machine-checked unbounded theorem in `specs/lean/` passing `Audit.lean` with zero forbidden axioms or constructs.
- `[MODEL-CHECKED: IronTLA]`: Exhaustively checked within documented finite `.cfg` bounds via `irontla` with `distinct states > 1`.
- `[VERIFIED-IR: LLVM 23]`: Validated by `mlir-opt --verify-diagnostics` and/or `opt -passes=verify`.
- `[DIFF-TESTED: Lean 4]`: Verified against Official Lean 4 (`v4.37.0-rc2`) on both positive and adversarial negative test suites.

---

## 5. Kernel-vs-Frontend TCB Isolation

TitaniumLEAN enforces a strict architectural boundary inside `specs/lean/Titanium/`:

- **Trusted Kernel (`specs/lean/Titanium/Kernel/`)**: Minimal, audited type checker, universe/expression representation, WHNF/definitional equality, inductive/quotient rules, and environment checker.
- **Untrusted Frontend (`specs/lean/Titanium/Frontend/`)**: Parser, elaborator, tactic engine, and CLI.

A bug in the frontend **MUST NEVER** allow an ill-typed or unsound proof term to pass the kernel. Every term produced by the frontend is independently type-checked by the kernel before acceptance.

---

## 6. Adversarial & Differential Soundness Testing

As a drop-in replacement for Official Lean 4 (`v4.37.0-rc2`), TLEAN must match Official Lean 4's kernel acceptance/rejection semantics and CLI compatibility across **two** mandatory corpora under `tests/`:

1. **Positive Corpus**: Valid Lean 4 kernel exports and `.lean` programs that must be accepted with identical types and reductions as Official Lean 4, including `tests/positive/{kernel_typecheck,inductive_and_prop_irrel,level_and_env}.lean` and the live Official Lean 4 `v4.37.0-rc2` export round-trip oracle (`tests/positive/live_export_oracle.lean`) verifying native `tlean --check-export` acceptance (`0`) and tampered `#DEF` rejection (`1`).
2. **Adversarial Negative Corpus**: Deliberately malformed or unsound inputs that **MUST** be rejected by TitaniumLEAN's kernel, including:
   - Invalid or cyclic universe levels
   - Non-strictly-positive inductive definitions
   - Illegal large elimination from `Prop`
   - Unsound quotient reductions
   - Out-of-bounds or malformed De Bruijn indices
   - Duplicate, shadowed, or cyclic environment declarations

---

## 7. Deterministic & Reproducible Builds (Auto-Generation Only)

All `.mlir` and `.ll` files under `generated/` **MUST** be **100% auto-generated** exclusively from `specs/lean/` and `specs/tla/`, and **100% deterministic** across machines and timestamps:

- **Zero Hand-Written IR**: Hand-written `.ll` or `.mlir` files (including bootstrap stubs, runtime shims, or manual IR patches) are strictly forbidden. `git ls-files '*.ll' '*.mlir'` **MUST** always be empty.
- **Forbidden in Generated IR**: Wall-clock timestamps, absolute host filesystem paths, usernames, hostnames, or nondeterministic map/set iteration order.
- **Required Provenance Metadata**: Every generated `.ll`/`.mlir` file **MUST** begin with an `AUTO-GENERATED FROM MODEL SPECS - DO NOT EDIT` header containing repo-relative specification paths, SHA-256 digests of the originating Lean 4 / TLA+ spec files, and pinned toolchain versions.
- **Bit-for-Bit Verification**: Re-running the Stage-0 or Stage-1 emitter from a clean checkout must produce identical SHA-256 checksums for every file in `generated/`.

---

## 8. Independent Community Audit Checklist

Any third party can independently audit TitaniumLEAN from a clean checkout (or run `make audit` and `make verify` as turnkey commands):

0. **Verify Zero Hand-Written / Committed IR**:
   ```bash
   test -z "$(git ls-files '*.ll' '*.mlir')"
   ```
   Confirm zero `.ll` or `.mlir` files are tracked in git.
1. **Verify Lean 4 Specs & Axiom Allowlist**:
   ```bash
   cd specs/lean && lake build
   ```
   Confirm zero `sorry`/`admit`, zero forbidden constructs, and clean `Audit.lean` execution.
2. **Verify TLA+ Models with IronTLA**:
   ```bash
   ${IRONTLA:-irontla} -config specs/tla/<spec>.cfg specs/tla/<spec>.tla
   ```
   Confirm `distinct states > 1` and zero invariant, property, or deadlock violations.
3. **Regenerate & Verify Determinism**:
   Run the Lean 4 emitter to populate `generated/`, verify SHA-256 hashes match across clean runs, and inspect provenance headers.
4. **Verify IR & Lower with LLVM 23**:
   ```bash
   ${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}/mlir-opt --verify-diagnostics generated/<module>.mlir
   ${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}/opt -passes=verify generated/<module>.ll -o /dev/null
   ```
5. **Run Positive & Adversarial Differential Tests**:
   Execute `make verify` (or `tests/run_diff_tests.sh`) against Official Lean 4 (`v4.37.0-rc2`) and verify 100% agreement on accepted cases, adversarial negative rejections, and the live Official Lean 4 export round-trip oracle (`tests/positive/live_export_oracle.lean`).
6. **Verify Clean-Room Stage 2 / Stage 3 Self-Hosting**:
   Run `make stage2` and confirm Gate 8 passes with `lean`, `lake`, and `elan` stripped from `PATH`: `Stage 1 == Stage 2 == Stage 3` MLIR SHA-256 bit-for-bit parity, live source-mutation anti-quine check on `Level.lean`, and `build/tlean_stage2` execution (`--self-test`, `--audit-project`, `--run`, and `.lean` differential fixtures).
