# TitaniumLEAN — Agent & Contributor Constitution (`AGENTS.md`)

> **Mission**: TitaniumLEAN is the only truly Spec-Driven Developed (SDD) reimplementation of Lean (Lean 4). Every mathematical rule, operational semantics, runtime state machine, and executable instruction is formally specified first, machine-verified, and compiled exclusively to LLVM IR / MLIR from those specifications.

---

## 1. Non-Negotiable Iron Laws

### Law 1: Spec-First, Spec-Only Source of Truth
Every kernel rule, type-theoretic judgment, reduction rule, memory/concurrency state machine, and lowering pass **MUST** originate in formal specifications under `specs/lean/` and `specs/tla/`. Code without a corresponding, verified specification is forbidden.

### Law 2: Dual-Specification Discipline
1. **Lean 4 Specifications (`specs/lean/`)**:
   - Cover type theory, universe levels, expressions (De Bruijn indices), lifting/substitution, WHNF & reduction, definitional equality, inductive/quotient rules, environment validity, and verified lowering/codegen.
   - Validated using **official Lean 4** (`lake build`, pinned to `leanprover/lean4:v4.37.0-rc2`) until Stage 1 self-hosting is achieved.
   - **Zero `sorry`**, **zero `admit`**, and **zero unapproved axioms** (audited via `#print axioms`).
2. **TLA+ Specifications (`specs/tla/`)**:
   - Cover state machines, concurrency/parallel checking, memory/arena/RC lifecycle, environment import DAGs, and checker protocol safety & liveness invariants.
   - Model-checked **exclusively with IronTLA (`irontla`)** for extreme speed.
   - **Java TLC (`tla2tools.jar`) is strictly forbidden.**

### Law 3: Generated LLVM IR / MLIR Only
- **All executable code SHALL be generated in LLVM IR (`.ll`) and/or MLIR (`.mlir`) solely from the Lean 4 and TLA+ specifications.**
- **Zero hand-written implementation code**: No hand-written C, C++, Rust, Go, Python, or hand-edited `.ll`/`.mlir` files for any kernel, runtime, or compiler logic.
- **Emitter placement**: The code generator itself lives inside the Lean 4 specification project (`specs/lean/Titanium/Codegen/`). During Stage 0, official Lean 4 verifies the specs and executes the emitter to produce `.mlir`/`.ll`, which LLVM 23 compiles into the native Stage 1 binary, targeting bit-for-bit Stage 2 self-hosting.

### Law 4: Provenance & Traceability
Every generated `.mlir` and `.ll` file under `generated/` **MUST** embed provenance metadata (comments/attributes) referencing the originating Lean 4 / TLA+ specification modules and content hashes. Generated files are deterministically reproducible build outputs and **MUST NEVER** be edited by hand.

### Law 5: Small Atomic Tasks + Append-Only `PROGRESS.md` + Commit
- Work in small, verifiable, atomic tasks.
- After every completed task, **append** a concise, dated entry to `PROGRESS.md` documenting:
  - What changed
  - Which Lean 4 proofs, IronTLA checks, and LLVM/MLIR verifications ran
  - Commit scope
- **Never** rewrite, reorder, or delete prior entries in `PROGRESS.md`.
- Create a clean git commit immediately after appending `PROGRESS.md`.

---

## 2. Planned Repository Layout

```text
TitaniumLEAN/
├── AGENTS.md           # Hardened SDD constitution (this file)
├── README.md           # Project overview, architecture, and roadmap
├── PROGRESS.md         # Append-only task & verification log
├── .gitignore          # Excludes .lake/, generated/, build/, binaries
├── specs/
│   ├── lean/           # Lean 4 Lake project (lakefile.toml, lean-toolchain)
│   │   └── Titanium/   # Kernel specs, metatheory proofs, and Codegen/ emitter
│   └── tla/            # TLA+ (.tla + .cfg) specs checked exclusively with irontla
├── generated/          # Deterministically generated .mlir and .ll (gitignored)
├── build/              # Lowered object files and native binaries (gitignored)
├── tests/              # Differential test suites vs official Lean 4
└── docs/               # Architecture Decision Records (ADRs) & traceability
```

---

## 3. Toolchain & Verification Commands

| Tool | Purpose | Command / Location |
| :--- | :--- | :--- |
| **Official Lean 4** | Validate Lean specs & proofs, run Stage-0 emitter | `lean --version` (`4.37.0-rc2`), `lake build` |
| **IronTLA** | Exhaustive TLA+ model checking (exclusive) | `${IRONTLA:-irontla} -config <spec>.cfg <spec>.tla` |
| **LLVM / MLIR 23** | Verify, lower, and compile `.mlir` / `.ll` | `/opt/homebrew/opt/llvm/bin/{mlir-opt,mlir-translate,opt,llc,clang}` |

> **Note on IronTLA**: If `irontla` is not on `PATH`, set `IRONTLA` (or build from `/Users/mio/MioLab/work/irontla`). Never substitute Java TLC.

---

## 4. Hardened SDD Loop (8-Step Gate)

Every feature or change **MUST** pass all applicable gates in order:

1. **Specify**: Define or update the Lean 4 specification (`specs/lean/`) and/or TLA+ specification (`specs/tla/`).
2. **Prove (Lean 4)**: Run `lake build` and verify zero `sorry`, zero `admit`, and clean `#print axioms` output.
3. **Model-Check (IronTLA)**: Run `${IRONTLA:-irontla} -config <spec>.cfg <spec>.tla` and verify zero invariant, property, or deadlock violations.
4. **Emit IR**: Regenerate `.mlir` / `.ll` outputs into `generated/` solely via the Lean 4 emitter (`specs/lean/Titanium/Codegen/`).
5. **Verify IR**: Validate generated IR using `/opt/homebrew/opt/llvm/bin/mlir-opt --verify-diagnostics` and/or `/opt/homebrew/opt/llvm/bin/opt -passes=verify`.
6. **Lower & Compile**: Lower `.mlir` -> `.ll` (`mlir-translate --mlir-to-llvmir`) and compile to native objects/binaries via LLVM 23 (`opt`, `llc`, `clang`) into `build/`.
7. **Differential Test**: Run differential tests (`tests/`) comparing TitaniumLEAN behavior against official Lean 4 (`4.37.0-rc2`).
8. **Log & Commit**: Append an entry to `PROGRESS.md` and create an atomic git commit.

---

## 5. Strict Prohibitions

- **NO** `sorry`, `admit`, or unapproved custom axioms in `specs/lean/`.
- **NO** Java TLC (`tla2tools.jar`) — **IronTLA only**.
- **NO** hand-written `.ll` or `.mlir` implementation files, and **NO** hand-written C, C++, Rust, Go, or Python kernel/runtime/compiler code.
- **NO** skipping any verification gate in the 8-Step SDD Loop.
- **NO** editing or deleting historical entries in `PROGRESS.md`.
