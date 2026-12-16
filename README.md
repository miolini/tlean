# TitaniumLEAN

**TitaniumLEAN** is a hardened, 100% **Spec-Driven Developed (SDD)** reimplementation of Lean (Lean 4) where **all executable code is generated in LLVM IR / MLIR exclusively from formal Lean 4 and TLA+ specifications**.

There is no hand-written C, C++, Rust, Go, Python, or hand-edited LLVM/MLIR implementation code anywhere in the kernel, runtime, or compiler. Every type-theoretic judgment, reduction rule, memory/concurrency state machine, and lowering pass is formally specified, machine-verified, and deterministically lowered to native machine code.

---

## Core Pillars

1. **Mathematical & Kernel Specifications in Lean 4 (`specs/lean/`)**
   - Formalizes universe levels, expressions (De Bruijn indices), lifting/substitution, WHNF & reduction, definitional equality, inductive/quotient rules, environment validity, and the verified MLIR/LLVM IR emitter (`Titanium/Codegen/`).
   - Validated using **official Lean 4** (`leanprover/lean4:v4.37.0-rc2`) with zero `sorry`, zero `admit`, and zero unapproved axioms.
2. **Systems, Concurrency & Memory Specifications in TLA+ (`specs/tla/`)**
   - Formalizes arena/RC memory lifecycles, parallel checking, task scheduling, environment import DAGs, and checker protocol invariants.
   - Model-checked **exclusively with [IronTLA](https://github.com/miolini/irontla)** (`irontla`) for extreme speed. Java TLC is strictly forbidden.
3. **Pure Generated MLIR / LLVM IR Backend (`generated/` -> `build/`)**
   - All `.mlir` and `.ll` artifacts are deterministically emitted from the verified Lean 4 and TLA+ specifications with embedded provenance metadata, then verified and compiled via **LLVM / MLIR 23**.
4. **Self-Hosting Bootstrap Path**
   - **Stage 0**: Official Lean 4 verifies `specs/lean/` and runs the emitter to generate `.mlir` / `.ll`.
   - **Stage 1**: LLVM 23 compiles the generated IR into the native `titanium-lean` binary.
   - **Stage 2**: Native `titanium-lean` re-verifies and re-emits itself, targeting bit-for-bit reproducibility.

---

## Architecture Pipeline

```mermaid
flowchart LR
    L["Lean 4 Specs (specs/lean/)"] --> OL["Official Lean 4 (lake build)"]
    T["TLA+ Specs (specs/tla/)"] --> IT["IronTLA (irontla)"]
    OL -->|"Verified Emitter"| IR["Generated MLIR / LLVM IR (generated/)"]
    IT -->|"Verified State Machines"| IR
    IR -->|"mlir-opt / opt -passes=verify"| LLVM["LLVM 23 Lowering (mlir-translate, llc, clang)"]
    LLVM --> BIN["Native Binary (build/titanium-lean)"]
    BIN -->|"Differential Testing"| DIFF["Official Lean 4 Oracle"]
```

---

## Phased Roadmap

- **Phase 0 — Constitution & Toolchain**: Initialize repository, `.gitignore`, `AGENTS.md`, `README.md`, and `PROGRESS.md`; verify Official Lean 4, IronTLA, and LLVM/MLIR 23.
- **Phase 1 — Kernel Core Specs**: Formalize Universe Levels, Expressions (De Bruijn), Lifting/Substitution, and Environment structures in Lean 4; model Environment/Memory state machines in TLA+ (IronTLA).
- **Phase 2 — Reduction Engine & Definitional Equality**: Formalize WHNF, $\beta/\delta/\zeta/\iota/\eta$ reduction, and Proof Irrelevance in Lean 4; model concurrency and task scheduling in TLA+.
- **Phase 3 — Type Checker, Inductives & Quotients**: Formalize bidirectional type checking, positivity/eliminator rules, quotient types, and kernel soundness proofs.
- **Phase 4 — Verified MLIR / LLVM IR Codegen & Differential Testing**: Implement the spec-driven MLIR/LLVM IR emitter in `specs/lean/Titanium/Codegen/`, compile via LLVM 23, and run differential tests against Official Lean 4.
- **Phase 5 — Frontend & Self-Hosting Bootstrap**: Specify parser, elaborator, and module system; achieve Stage 1 native execution and Stage 2 bit-for-bit self-hosting.

---

## Toolchain Requirements

| Component | Version / Binary | Notes |
| :--- | :--- | :--- |
| **Official Lean 4** | `leanprover/lean4:v4.37.0-rc2` (`lean`, `lake`) | Stage-0 proof & emitter validation |
| **IronTLA** | `irontla` (`${IRONTLA:-irontla}`) | Exclusive TLA+ model checker |
| **LLVM / MLIR** | LLVM 23 (`/opt/homebrew/opt/llvm/bin/`) | `mlir-opt`, `mlir-translate`, `opt`, `llc`, `clang` |

---

## Repository Structure & Workflow

See [`AGENTS.md`](AGENTS.md) for the non-negotiable SDD Iron Laws, 8-step verification gate, and strict prohibitions. See [`PROGRESS.md`](PROGRESS.md) for the append-only log of completed tasks, verifications, and commits.
