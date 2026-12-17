# TitaniumLEAN (tlean)

A drop-in replacement for Lean 4 (`lean`) where all code is generated from formal specs.

There is no hand-written C, Rust, Python, or LLVM IR in this repo. Instead, the language rules live in Lean 4 files (`specs/lean/`) and the runtime state machines live in TLA+ (`specs/tla/`). Everything compiles straight from those specs into LLVM IR and a native `tlean` binary.

## Getting started

```bash
make build    # build ./build/tlean
make verify   # run the full test and check suite
```

Basic commands:

```bash
./build/tlean file.lean                  # type-check a Lean file
./build/tlean --stdin < file.lean        # read from stdin
./build/tlean --check-export file.export # check a lean4export file
./build/tlean --audit-project specs/lean # check project specs against repo rules
./build/tlean --self-test                # run built-in checks
./build/tlean --help
```

Exit codes: `0` means ok, `1` means the check failed, `2` means bad flags or a missing file.

## How it works

1. The type checker, parser, and code generator are written as Lean 4 specs in `specs/lean/` and checked with `lake build`.
2. Concurrency, memory layout, and bootstrap safety are checked in `specs/tla/` using [IronTLA](https://github.com/miolini/irontla).
3. The spec emitter outputs MLIR, which LLVM 23 verifies and compiles into `build/tlean`. Generated IR is never committed to git.
4. Tests in `tests/` compare `tlean` directly against Official Lean 4 (`v4.37.0-rc2`) on both valid and broken inputs.

## What works today

- Core Lean 4 kernel checking (universes, expressions, reduction, inductives, quotients, projections)
- Checking `lean4export` files, including live output from Official Lean 4
- Direct `.lean` file checking for the core language subset
- Built-in project auditor (`--audit-project`) and SHA-256 (`--sha256`)

Still in progress: full Stage-2 self-hosting (building `tlean` with `tlean` alone, no official `lean` needed) and wider `.lean` syntax/tactic support.

## What you need

- Official Lean 4 (`v4.37.0-rc2`)
- [IronTLA](https://github.com/miolini/irontla) (`irontla`)
- LLVM / MLIR 23 (`mlir-opt`, `mlir-translate`, `opt`, `clang`)

## More info

- [AGENTS.md](AGENTS.md) - project rules and build gates
- [docs/TRUST_MODEL.md](docs/TRUST_MODEL.md) - trust boundary and audit details
- [docs/TRACEABILITY.md](docs/TRACEABILITY.md) - spec-to-IR map
- [CHANGELOG.md](CHANGELOG.md), [CONTRIBUTING.md](CONTRIBUTING.md), [SECURITY.md](SECURITY.md), [PROGRESS.md](PROGRESS.md), [LICENSE](LICENSE)
