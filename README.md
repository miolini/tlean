# TitaniumLEAN (TLEAN)

**TitaniumLEAN (TLEAN)** — invoked via the `tlean` CLI — is a **drop-in replacement for official Lean 4 (`lean`)**, built with hardened, 100% **Spec-Driven Development (SDD)** where **all executable code is generated in LLVM IR / MLIR exclusively from formal Lean 4 and TLA+ specifications**.

There is **zero** hand-written C, C++, Rust, Go, Python, or hand-written/hand-edited LLVM IR (`.ll`) or MLIR (`.mlir`) anywhere in the kernel, runtime, or compiler — not even stubs, shims, or manual patches. 100% of executable IR is auto-generated solely from the formal Lean 4 and TLA+ model specifications and is never committed to git. Every type-theoretic judgment, reduction rule, memory/concurrency state machine, and lowering pass is formally specified, machine-verified, and deterministically lowered to native machine code.

---

## Why the Community Can Trust TitaniumLEAN

Trust in a proof assistant comes from **minimizing the Trusted Computing Base (TCB)** and **making every claim independently auditable**:

1. **Explicit, Shrinking TCB (Stage 0 -> Stage 1 -> Stage 2)**
   - **Stage 0**: Official Lean 4 (`v4.37.0-rc2`) validates `specs/lean/` and executes the emitter; IronTLA checks `specs/tla/`; LLVM 23 compiles the generated IR.
   - **Stage 1**: Official Lean 4's runtime is eliminated from execution — TLEAN runs as the native LLVM-compiled `tlean` binary (`build/tlean`).
   - **Stage 2**: Native `tlean` re-verifies `specs/lean/` and emits `.mlir`/`.ll` **bit-for-bit identical (SHA-256 verified)** to Stage 1.
2. **Strict Axiom Allowlist & Automated `Audit.lean`**
   - Metatheory proofs may use only `propext`, `Quot.sound`, and (only where unavoidable) `Classical.choice`. Executable kernel and codegen specs are **constructive-only**.
   - `sorry`, `admit`, custom `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[implemented_by]`, `@[extern]`, and `partial` in verified kernel specs are strictly forbidden and mechanically rejected by `Audit.lean` on every `lake build`.
3. **Anti-Vacuity IronTLA Model Checking**
   - Every TLA+ spec is checked exclusively with [IronTLA](https://github.com/miolini/irontla) (`irontla`; Java TLC is forbidden), must explore `distinct states > 1`, documents explicit finite `.cfg` bounds, and includes negative/mutation sanity checks proving invariant violations are caught.
4. **Strict Kernel vs. Frontend TCB Isolation**
   - `Titanium/Kernel/` is strictly isolated from `Titanium/Frontend/` (parser, elaborator, tactics, CLI). Frontend bugs can never bypass kernel type-checking.
5. **Positive & Adversarial Negative Differential Testing**
   - Tested against Official Lean 4 (`v4.37.0-rc2`) on both valid programs and an adversarial negative corpus (cyclic universes, non-positive inductives, illegal `Prop` large elimination, unsound quotients, malformed De Bruijn indices).
6. **Honest Assurance Taxonomy**
   - Every claim is tagged `[PROVED: Lean 4]`, `[MODEL-CHECKED: IronTLA]`, `[VERIFIED-IR: LLVM 23]`, or `[DIFF-TESTED: Lean 4]` — never conflating bounded model checking or testing with unbounded proof.

See [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md) for the complete TCB analysis and step-by-step **Independent Community Audit Checklist**.

---

## Core Pillars

1. **Mathematical & Kernel Specifications in Lean 4 (`specs/lean/`)**
   - Formalizes universe levels, expressions (De Bruijn indices), lifting/substitution, WHNF & reduction, definitional equality, inductive/quotient rules, environment validity, and the verified MLIR/LLVM IR emitter (`Titanium/Codegen/`).
   - Validated using **official Lean 4** (`leanprover/lean4:v4.37.0-rc2`) with automated `Audit.lean` enforcement.
2. **Systems, Concurrency & Memory Specifications in TLA+ (`specs/tla/`)**
   - Formalizes arena/RC memory lifecycles, parallel checking, task scheduling, environment import DAGs, and checker protocol invariants.
   - Model-checked **exclusively with [IronTLA](https://github.com/miolini/irontla)** (`irontla`) for extreme speed. Java TLC is strictly forbidden.
3. **Pure Auto-Generated MLIR / LLVM IR Backend (`generated/` -> `build/`)**
   - Zero hand-written `.ll` or `.mlir` is permitted (no stubs, shims, or manual patches; `git ls-files '*.ll' '*.mlir'` is always empty). All `.mlir` and `.ll` artifacts are deterministically auto-generated solely from the verified Lean 4 and TLA+ model specs with `AUTO-GENERATED FROM MODEL SPECS` SHA-256 provenance metadata, then verified and compiled via **LLVM / MLIR 23**.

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

## Phased Roadmap

- **Phase 0 — Constitution, Trust Model & Toolchain**: Initialize repository, `.gitignore`, `AGENTS.md`, `README.md`, `docs/TRUST_MODEL.md`, and `PROGRESS.md`; verify Official Lean 4, IronTLA, and LLVM/MLIR 23.
- **Phase 1 — Kernel Core Specs**: Formalize Universe Levels, Expressions (De Bruijn), Lifting/Substitution, and Environment structures in Lean 4; model Environment/Memory state machines in TLA+ (IronTLA).
- **Phase 2 — Reduction Engine & Definitional Equality**: Formalize WHNF, $\beta/\delta/\zeta/\iota/\eta$ reduction, and Proof Irrelevance in Lean 4; model concurrency and task scheduling in TLA+.
- **Phase 3 — Type Checker, Inductives & Quotients**: Formalize bidirectional type checking, positivity/eliminator rules, quotient types, and kernel soundness proofs.
- **Phase 4 — Verified MLIR / LLVM IR Codegen & Differential Testing**: Implement the spec-driven MLIR/LLVM IR emitter in `specs/lean/Titanium/Codegen/`, compile via LLVM 23, and run positive + adversarial differential tests against Official Lean 4.
- **Phase 5 — Frontend, Drop-In Compatibility & Self-Hosting Bootstrap**: Specify parser, elaborator, module system, and full drop-in CLI/module compatibility with official Lean 4; achieve Stage 1 native execution and Stage 2 bit-for-bit self-hosting.

---

## Portable Toolchain Requirements

| Component | Version / Binary | Notes |
| :--- | :--- | :--- |
| **Official Lean 4** | `leanprover/lean4:v4.37.0-rc2` (`lean`, `lake`) | Stage-0 proof, `Audit.lean`, & emitter validation |
| **IronTLA** | `irontla` (`${IRONTLA:-irontla}`) | Exclusive TLA+ model checker ([miolini/irontla](https://github.com/miolini/irontla)) |
| **LLVM / MLIR** | LLVM 23 (`${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}` or `PATH` on Linux) | `mlir-opt`, `mlir-translate`, `opt`, `llc`, `clang` |

---

## Repository Structure & Workflow

- [`docs/TRUST_MODEL.md`](docs/TRUST_MODEL.md) — Staged TCB, axiom allowlist, IronTLA anti-vacuity policy, assurance taxonomy, and community audit checklist.
- [`AGENTS.md`](AGENTS.md) — Non-negotiable SDD Iron Laws, 8-step verification gate, and strict prohibitions.
- [`PROGRESS.md`](PROGRESS.md) — Append-only log of completed tasks, verifications, and commits.
