# TitaniumLEAN (tlean)

A drop-in replacement for Lean 4 (`lean`) where all code is generated from formal specs.

There is no hand-written C, Rust, Python, or LLVM IR in this repo. Instead, the language rules live in Lean 4 files (`specs/lean/`) and the runtime state machines live in TLA+ (`specs/tla/`). Everything compiles straight from those specs into LLVM IR and a native `tlean` binary.

## Getting started

```bash
make build    # build ./build/tlean
make stage2   # self-host Stage 2 ./build/tlean_stage2 without official Lean
make verify   # run the full test and check suite (Gates 0-8)
```

Basic commands:

```bash
./build/tlean file.lean                                # type-check a Lean file
./build/tlean --run file.lean                          # evaluate #eval definitions in a Lean file
./build/tlean --stdin < file.lean                      # read from stdin
./build/tlean --self-host . generated/stage2/tlean_kernel.mlir  # emit MLIR without official Lean
./build/tlean --check-export file.export               # check a lean4export file
./build/tlean --check-olean file.olean                 # validate a Lean 4 .olean artifact
./build/tlean --inspect-olean file.olean               # inspect .olean header, imports, and constants
./build/tlean --verify-olean-kernel file.olean         # verify .olean constants in the kernel
./build/tlean --audit-project specs/lean               # check project specs against repo rules
./build/tlean --self-test                              # run built-in checks
./build/tlean --help
```

Exit codes: `0` means ok, `1` means the check failed, `2` means bad flags or a missing file.

## How it works

1. The type checker, parser, and code generator are written as Lean 4 specs in `specs/lean/` and checked with `lake build`.
2. Concurrency, memory layout, and bootstrap safety are checked in `specs/tla/` using [IronTLA](https://github.com/miolini/irontla).
3. The spec emitter outputs MLIR, which LLVM 23 verifies and compiles into `build/tlean`. Generated IR is never committed to git.
4. Tests in `tests/` compare `tlean` directly against Official Lean 4 (`v4.37.0-rc2`) on both valid and broken inputs.

## What works today

- Core Lean 4 kernel checking (universes, expressions, reduction, inductives, quotients, parametric projections, general `#REC` iota reduction, and closed-expr DAG type memoization across 2M expr / 256K const arenas)
- Checking `lean4export` files (`--check-export`) and `.olean` v2/v4 compacted-region artifacts (`--check-olean`, `--inspect-olean`, `--verify-olean-kernel`), including exact-size `malloc` I/O, transitive `ModuleData.imports`, `O(1)` symbol hash table + DAG memoization, and live Mathlib/Batteries `.olean` slices (`RiemannZeta.olean`, `DirichletContinuation.olean`, `DirichletCharacter/Basic.olean`, `Complex/Basic.olean`, `Mathlib.olean`, `Mathlib.Init`)
- Direct `.lean` file checking and `#eval` execution (`--run`), including `import` resolution (`-I`, `.olean` fallback), UTF-8 Unicode math syntax (`∀`, `∃`, `→`, `↔`, `¬`, `∧`, `∨`, `≠`, `≤`, `≥`, `×`, `⟨a, b⟩`, `.1`/`.2`), bare `∀` binders, `¬∃`/`¬∀` prefix chaining, unary `-`, `show ... from ...`, dotted field/method projection, `open scoped`, `variable (...)`, `noncomputable section`, implicit `{x}`/`[Inst]` arguments with unification and `class`/`instance` resolution, `namespace`/`section`/`open`/`private`/`protected`, `Bool` + `if ... then ... else ...`, and Mathlib-grade `by` tactics (`rfl`, `exact`, `assumption`, `intro`, `apply`, `have`, `let`, `constructor`, `left`/`right`, `use`/`exists`, `refine`, `trivial`, `contradiction`, `cases`, `rw`/`←`, `simp`, `ext`, `obtain`, `rcases`, `unfold`, `show`, `rw/simp at h`, `by_cases`, `by_contra`, `push_neg`, `subst`, `congr`, `specialize`, `clear`, `exfalso`, `norm_num`, `omega`, `linarith`, `ring`)
- Full Stage-2 / Stage-3 self-hosting (`--self-host`, `make stage2`, bit-for-bit `Stage 1 == Stage 2 == Stage 3` MLIR parity with `lean` and `lake` stripped from `PATH`)
- Built-in project auditor (`--audit-project`) and FIPS 180-4 SHA-256 (`--sha256`)

Wider Lean 4 stdlib and tactic coverage continues to grow while keeping 0 axioms in the kernel, frontend, and pure codegen specs.

## What you need

- Official Lean 4 (`v4.37.0-rc2`)
- [IronTLA](https://github.com/miolini/irontla) (`irontla`)
- LLVM / MLIR 23 (`mlir-opt`, `mlir-translate`, `opt`, `clang`)

## More info

- [AGENTS.md](AGENTS.md) - project rules and build gates
- [docs/TRUST_MODEL.md](docs/TRUST_MODEL.md) - trust boundary and audit details
- [docs/TRACEABILITY.md](docs/TRACEABILITY.md) - spec-to-IR map
- [CHANGELOG.md](CHANGELOG.md), [CONTRIBUTING.md](CONTRIBUTING.md), [SECURITY.md](SECURITY.md), [PROGRESS.md](PROGRESS.md), [LICENSE](LICENSE)
