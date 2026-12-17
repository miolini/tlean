# TitaniumLEAN (TLEAN) - Agent & Contributor Constitution (`AGENTS.md`)

> **Mission**: TitaniumLEAN (**TLEAN**, CLI tool: `tlean`) is a **drop-in replacement for official Lean 4 (`lean`)** and a Spec-Driven Developed (SDD) reimplementation of Lean. Every mathematical rule, operational semantics, runtime state machine, and executable instruction is formally specified first, machine-verified, and compiled exclusively to LLVM IR / MLIR from those specifications. See [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md) for the full community trust boundary and audit specification.

---

## 1. Non-Negotiable Iron Laws

### Law 1: Spec-First, Spec-Only Source of Truth
Every kernel rule, type-theoretic judgment, reduction rule, memory/concurrency state machine, and lowering pass **MUST** originate in formal specifications under `specs/lean/` and `specs/tla/`. Code without a corresponding, verified specification is forbidden.

### Law 2: Dual-Specification Discipline & Anti-Vacuity
1. **Lean 4 Specifications (`specs/lean/`)**:
   - Cover type theory, universe levels, expressions (De Bruijn indices), lifting/substitution, WHNF & reduction, definitional equality, inductive/quotient rules, environment validity, and verified lowering/codegen.
   - Validated using **official Lean 4** (`lake build`, pinned to `leanprover/lean4:v4.37.0-rc2`) until Stage 1 self-hosting is achieved.
   - **Strict Axiom Allowlist**:
     - *Metatheory proofs*: ONLY `propext`, `Quot.sound`, and (only where non-constructive mathematics is unavoidable) `Classical.choice`.
     - *Executable kernel specs & pure codegen lowering (`Titanium/Kernel/`, non-boundary `Titanium/Codegen/`)*: Constructive only (0 axioms): **NO** `Classical.choice`, **NO** `noncomputable`. Only the explicit stdlib `String`/`IO`/evaluator boundary enumerated in `Audit.lean` (`codegenStdlibBoundary`: `SHA256`, `printModule`, `emitKernelMLIR`, `buildKernelModule`, `lookupFunc`, `evalOps*`, `evalFunc*`) may use standard `allowedAxioms` (`propext`, `Quot.sound`, `Classical.choice`).
     - *Strictly forbidden everywhere in `specs/lean/`*: `sorry`, `admit`, `sorryAx`, custom `axiom` declarations, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by ...]`, `@[extern ...]`, `dbg_trace`, and `partial` in verified kernel specifications.
   - **Automated Axiom Audit**: `specs/lean/Titanium/Audit.lean` **MUST** run as part of `lake build`, dynamically scan the entire `Titanium.*` namespace (no manual symbol lists; default-deny on unknown sub-namespaces), and mechanically enforce the axiom allowlist and 0-`unsafe` policy on all declarations.
2. **TLA+ Specifications (`specs/tla/`)**:
   - Cover state machines, concurrency/parallel checking, memory/arena/RC lifecycle, environment import DAGs, and checker protocol safety & liveness invariants.
   - Model-checked **exclusively with IronTLA (`irontla`)**. **Java TLC (`tla2tools.jar`) is strictly forbidden.**
   - **Anti-Vacuity & Mutation Checks**: Every run must verify `distinct states > 1`, document finite `.cfg` bounds explicitly, include at least one negative/mutation sanity check proving safety violations are caught, and record the `irontla` version/commit, distinct states, total states, and diameter in `PROGRESS.md`.

### Law 3: Auto-Generated LLVM IR / MLIR Only (Zero Hand-Written Implementation Code)
- **All executable code SHALL be auto-generated in LLVM IR (`.ll`) and/or MLIR (`.mlir`) solely from the Lean 4 and TLA+ model specifications (`specs/lean/` and `specs/tla/`).**
- **Zero hand-written `.ll` or `.mlir` anywhere**: Hand-writing or manually editing `.ll` or `.mlir` files is **strictly forbidden**, including bootstrap stubs, runtime shims, memory allocators, syscall wrappers, or manual IR patches.
- **Zero hand-written host-language implementation code**: No hand-written C, C++, Rust, Go, or Python files for any kernel, runtime, memory manager, parser, elaborator, or compiler logic. No unverified C/Rust FFI libraries may be linked into the kernel or runtime.
- **Mechanical enforcement**:
  - `git ls-files '*.ll' '*.mlir'` **MUST** always be empty (generated IR is never committed).
  - Every generated `.ll` / `.mlir` file **MUST** begin with a deterministic `AUTO-GENERATED FROM MODEL SPECS - DO NOT EDIT` provenance header containing SHA-256 hashes of input spec files.
  - Any `.ll` or `.mlir` file that is not bit-for-bit reproducible from the model specs is a constitution violation.
- **Build orchestration**: Thin CI/build orchestration wrappers may only invoke pinned tools (`lake`, `irontla`, LLVM 23) and **MUST** contain zero compiler or kernel logic.
- **Emitter placement & typed-AST rule**: The code generator itself lives inside the Lean 4 specification project (`specs/lean/Titanium/Codegen/`). Raw MLIR/LLVM text templates outside `Titanium/Codegen/MLIR.lean`'s `printModule` serializer are **strictly forbidden**: every lowered kernel operation **MUST** be constructed via the typed `MLIR` AST and accompanied by a `[PROVED: Lean 4]` semantic-preservation theorem in `Titanium/Metatheory/CodegenSoundness.lean`. During Stage 0, official Lean 4 verifies the specs and executes the emitter to produce `.mlir`/`.ll`, which LLVM 23 compiles into the native Stage 1 `tlean` binary (`build/tlean`), targeting bit-for-bit Stage 2 self-hosting.

### Law 4: Deterministic Provenance & Traceability
Every generated `.mlir` and `.ll` file under `generated/` **MUST** be deterministically reproducible and embed provenance metadata referencing repo-relative specification paths, SHA-256 hashes of input spec files, and pinned tool versions.
- **Strictly forbidden in generated IR**: Wall-clock timestamps, absolute host filesystem paths, usernames, hostnames, or nondeterministic map ordering.
- **Traceability Matrix**: `docs/TRACEABILITY.md` **MUST** map Lean 4 specs and TLA+ actions/invariants to generated IR modules and runtime assertions.
- Generated files **MUST NEVER** be edited by hand.

### Law 5: Small Atomic Tasks + Append-Only `PROGRESS.md` + Commit
- Work in small, verifiable, atomic tasks.
- After every completed task, **append** a concise, dated entry to `PROGRESS.md` documenting:
  - What changed
  - Which Lean 4 proofs (`Audit.lean`), IronTLA checks (with state counts), and LLVM/MLIR verifications ran
  - Commit scope
- **Never** rewrite, reorder, or delete prior entries in `PROGRESS.md`.
- Create a clean git commit immediately after appending `PROGRESS.md`.

### Law 6: Kernel TCB Isolation & Honest Claim Discipline
- **Kernel vs. Frontend Isolation**: Strictly isolate `specs/lean/Titanium/Kernel/` (small, audited trusted kernel) from `specs/lean/Titanium/Frontend/` (parser, elaborator, tactics, CLI). A frontend bug must never allow an invalid proof term to pass the kernel.
- **Assurance Taxonomy**: All claims in docs, commits, and `PROGRESS.md` **MUST** follow the exact taxonomy in [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md): `[PROVED: Lean 4]`, `[MODEL-CHECKED: IronTLA]`, `[VERIFIED-IR: LLVM 23]`, `[DIFF-TESTED: Lean 4]`. Never conflate bounded model checking or differential testing with unbounded mathematical proof.

### Law 7: Direct Technical Writing (No AI Slop, No Em-Dashes)
- **No em-dashes or en-dashes**: Never use Unicode em-dashes (`U+2014`) or en-dashes (`U+2013`) in documentation, code comments, commit messages, or generated headers. Use periods, colons, commas, parentheses, or ASCII `-`.
- **No AI slop**: Avoid filler, hype, buzzword padding (e.g., "delve", "tapestry", "seamless", "comprehensive", "it is worth noting", "not just X, it's Y"), emoji clutter, or padded restatements of obvious code.
- **Direct engineering prose**: State rules, invariants, commands, and diffs plainly and concisely.

### Law 8: Strict Semantic Versioning Policy (Patch-Only Auto-Increment)
- **Version format**: TitaniumLEAN (`tlean`) uses `MAJOR.MINOR.PATCH` semantic versioning (current baseline: `0.1.5`).
- **Patch-only automatic increments**: Automatic version increments are **strictly limited to the `PATCH` component** (e.g., `0.1.5` -> `0.1.6`).
- **User approval for `MAJOR` / `MINOR`**: Automatic `MAJOR` or `MINOR` version increments are **strictly forbidden** and may only occur with explicit user approval or order.
- **Single synchronized version**: Keep `specs/lean/lakefile.toml`, `specs/lean/Titanium/Codegen/Lower.lean`, and `tests/run_diff_tests.sh` synchronized on the exact same version string, enforced by `tests/run_diff_tests.sh`.

---

## 2. Planned Repository Layout

```text
TitaniumLEAN/
├── AGENTS.md               # Hardened SDD constitution (this file)
├── README.md               # Project overview, architecture, and roadmap
├── PROGRESS.md             # Append-only task & verification log
├── .gitignore              # Excludes .lake/, generated/, build/, binaries
├── specs/
│   ├── lean/               # Lean 4 Lake project (lakefile.toml, lean-toolchain)
│   │   └── Titanium/
│   │       ├── Kernel/     # Minimal trusted kernel specs
│   │       ├── Metatheory/ # Soundness & type-theory proofs
│   │       ├── Frontend/   # Untrusted parser, elaborator, CLI specs
│   │       ├── Codegen/    # Verified MLIR / LLVM IR emitter
│   │       └── Audit.lean  # Automated axiom & construct allowlist checker
│   └── tla/                # TLA+ (.tla + .cfg) specs checked exclusively with irontla
├── generated/              # Deterministically generated .mlir and .ll (gitignored)
├── build/                  # Lowered object files and native binaries, e.g. build/tlean (gitignored)
├── tests/                  # Positive & adversarial negative differential suites vs Lean 4
└── docs/
    ├── TRUST_MODEL.md      # TCB, axiom policy, and community audit checklist
    ├── TRACEABILITY.md     # Spec -> invariant/theorem -> IR traceability matrix
    └── LESSONS_LEARNED.md  # Append-only root-cause & mechanized-prevention log
```

---

## 3. Portable Toolchain & Verification Commands

| Tool | Purpose | Command / Location |
| :--- | :--- | :--- |
| **Official Lean 4** | Validate Lean specs, proofs & `Audit.lean`; run Stage-0 emitter | `lean --version` (`4.37.0-rc2`), `lake build` |
| **IronTLA** | Exhaustive TLA+ model checking (exclusive; [miolini/irontla](https://github.com/miolini/irontla)) | `${IRONTLA:-irontla} -config <spec>.cfg <spec>.tla` |
| **LLVM / MLIR 23** | Verify, lower, and compile `.mlir` / `.ll` | `${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}/{mlir-opt,mlir-translate,opt,llc,clang}` (or on `PATH` on Linux) |

> **Note**: Never substitute Java TLC (`tla2tools.jar`) for IronTLA, and never hardcode machine-specific `/Users/...` or `/home/...` paths in tracked documentation or scripts.

---

## 4. Hardened SDD Loop (8-Step Gate + Step 9 Retrospective)

> **No Prose-Only Rules & Zero-Warning Policy**: Every rule in `AGENTS.md` or `TRUST_MODEL.md` must have a mechanical gate (`Audit.lean`, IronTLA, or `tests/run_diff_tests.sh`), and builds/tests enforce zero warnings (`-DwarningAsError=true` on `lean`, `-Werror` on `clang`).

Every feature or change **MUST** pass all applicable gates in order:

1. **Specify**: Define or update the Lean 4 specification (`specs/lean/`) and/or TLA+ specification (`specs/tla/`).
2. **Prove & Audit (Lean 4)**: Run `lake build` (including `Audit.lean`) and verify zero `sorry`, zero `admit`, zero forbidden constructs, and clean `#print axioms` allowlist output.
3. **Model-Check (IronTLA)**: Run `${IRONTLA:-irontla} -config <spec>.cfg <spec>.tla`, verify `distinct states > 1` (anti-vacuity), and confirm zero invariant, property, or deadlock violations.
4. **Emit Deterministic IR**: Regenerate `.mlir` / `.ll` outputs into `generated/` solely via the Lean 4 emitter (`specs/lean/Titanium/Codegen/`) with deterministic SHA-256 provenance headers (zero timestamps or host paths).
5. **Verify IR**: Validate generated IR using `${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}/mlir-opt --verify-diagnostics` and/or `${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}/opt -passes=verify`.
6. **Lower & Compile**: Lower `.mlir` -> `.ll` (`mlir-translate --mlir-to-llvmir`) and compile to native objects/binaries via LLVM 23 (`opt`, `llc`, `clang`) into `build/`.
7. **Differential Test**: Run both **positive** and **adversarial negative** differential tests (`tests/`) verifying drop-in compatibility (CLI behavior, accepted/rejected programs, types, and reductions) against Official Lean 4 (`4.37.0-rc2`).
8. **Log & Commit**: Append an entry to `PROGRESS.md` (with exact Assurance Taxonomy tags and IronTLA metrics) and create an atomic git commit.
9. **Adversarial Retrospective & Gate Hardening (End of Phase/Milestone)**: Review all phase changes as a skeptical Lean community auditor, tag any root causes, mechanize prevention (type constraint, `Audit.lean` rule, TLA+ invariant, or `tests/run_diff_tests.sh` assertion), and append to `docs/LESSONS_LEARNED.md`.

---

## 5. Strict Prohibitions

- **NO** `sorry`, `admit`, `sorryAx`, custom `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by ...]`, `@[extern ...]`, `dbg_trace`, or `partial` in verified kernel specs under `specs/lean/`.
- **NO** Java TLC (`tla2tools.jar`): **IronTLA only**, and **NO** vacuous TLA+ checks (`distinct states <= 1`).
- **NO** hand-written `.ll` or `.mlir` implementation files (not even stubs, shims, or manual patches), **NO** committing `.ll`/`.mlir` to git, and **NO** hand-written C, C++, Rust, Go, or Python kernel/runtime/compiler code (or unverified FFI).
- **NO** nondeterministic timestamps, absolute host paths, or usernames in generated IR, and **NO** machine-specific paths in tracked documentation.
- **NO** skipping any verification gate in the 8-Step SDD Loop.
- **NO** editing or deleting historical entries in `PROGRESS.md`.
- **NO** AI slop or Unicode em-dashes (`U+2014`) / en-dashes (`U+2013`) in documentation, comments, specs, or commit messages.
- **NO** automatic `MAJOR` or `MINOR` version increments: only `PATCH` may increment automatically; `MAJOR`/`MINOR` changes require explicit user approval or order.
