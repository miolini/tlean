# TitaniumLEAN

[![TitaniumLEAN SDD Verification](https://github.com/miolini/tlean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/miolini/tlean/actions/workflows/ci.yml) [![Sponsor miolini on GitHub](https://img.shields.io/badge/Sponsor-miolini-ea4aaa?logo=githubsponsors&logoColor=white)](https://github.com/sponsors/miolini)

TitaniumLEAN (short name: tlean) is a new version of the Lean 4 theorem prover that is being built to serve as a drop-in replacement for official Lean.

Most programming languages and proof checkers are written by hand in languages like C, C++, or Rust. TitaniumLEAN takes a different approach. None of its working program code is written by hand. Instead, the team writes precise, formal rules describing how Lean should work, checks those rules with automated math and safety tools, and generates the runnable program directly from those rules.

## Why it is built this way

Lean is used to prove mathematical theorems and verify critical software. People who rely on those proofs need to trust that the checker itself does not have hidden bugs or shortcuts. By keeping the rules small, clear, and checked by machine, TitaniumLEAN aims to be easier for anyone in the community to inspect and trust.

## How it works

The language rules, parser, type checker, and code generator are written as formal specifications and checked automatically using official Lean. The rules for how the program manages memory, runs work safely, and rebuilds itself are also checked exhaustively using IronTLA.

From those checked rules, the project automatically generates the low-level code needed to build the final program. That generated code is never edited by hand and is not stored in the repository, so anyone with the tools can rebuild the exact same program from the specifications. Every change is also tested against official Lean on both valid examples and deliberately broken ones to confirm they agree.

## What it can do today

TitaniumLEAN can already check core Lean proofs, read saved Lean library and export files, and check and run standalone Lean files directly. It handles common math notation, definitions, structures, type classes, namespaces, imports, and many everyday proof steps.

Once built, TitaniumLEAN can also regenerate its own build output without needing official Lean installed, producing the exact same result across repeated rebuilds. It also includes a built-in checker that verifies the project specifications follow the repository rules.

Testing against real Mathlib libraries is actively underway. TitaniumLEAN can already load large parts of Mathlib, look up core definitions from analysis and number theory, and accept simple statements drawn from them.

## TitaniumLEAN v2 (`0.2.0`) Architecture

TitaniumLEAN `0.2.0` adds the verified v2 architecture stack while preserving drop-in Lean 4 compatibility and bit-for-bit Stage 2 self-hosting:

- **Verified QTT / 2LTT / LinearIR / TypedSSA Compiler (`specs/lean/Titanium/Compiler/`)**: `[PROVED: Lean 4]` constructive `0`-axiom compiler pipeline (`QTT.lean`, `Staging.lean`, `LinearIR.lean`, `LowerMLIR.lean`) with erasure, staging, linear ownership non-aliasing, and `TypedSSA -> MLIR` semantic preservation proofs in `Metatheory/CompilerSoundness.lean`.
- **Unified 32-bit Segmented-Arena Flat-Spine NbE Kernel (`specs/lean/Titanium/Kernel/V2/`)**: `[PROVED: Lean 4]` 2 MiB segmented chunks and 16-byte packed nodes (`Arena.lean`, `FlatSpineNbE.lean`, `KernelV2Soundness.lean`) plus `[MODEL-CHECKED: IronTLA]` chunk-bound and linear-exclusivity safety in `specs/tla/SegmentedArenaV2.tla`.
- **Zero-Copy Streaming Frontend & `--self-check` (`specs/lean/Titanium/Frontend/StreamingV2.lean`, `Codegen/V2CompiledLower.lean`)**: `[PROVED: Lean 4]` zero-copy `Slice` lexer/decimal/SWAR proofs (`FrontendV2Soundness.lean`), `[VERIFIED-IR: LLVM 23]` compiled v2 MLIR functions (`@tlean_v2_chunk_of`, `@tlean_v2_slot_of`, `@tlean_v2_pack_header`, `@tlean_v2_linear_check`, `@tlean_v2_self_check_verify`), and `[DIFF-TESTED: Lean 4]` `./build/tlean --self-check` CLI verification.

## What is still in progress

TitaniumLEAN is not yet a full replacement for official Lean on every large real-world project. Broader support for the full Lean standard library, more advanced proof tactics, and full checking of complex Mathlib theorems and proofs are still being built and tested. Performance and memory use on very large imported libraries are also being improved.

## Getting started and learning more

### Check a proof

With `build/tlean` already built, run this from the repository root in Bash or Zsh.

```sh
./build/tlean --stdin <<'LEAN'
theorem elementary_addition : (2 : Nat) + 3 = 5 := by
  rfl
LEAN
echo $?
```

TLean accepts this proof silently. The shell prints `0` for the exit code. To check a saved proof, pass its `.lean` file path as the only argument to `./build/tlean`.

| Exit code | Meaning |
| --- | --- |
| `0` | TLean accepted the proof. |
| `1` | TLean rejected the proof. For example, trying to prove `(0 : Nat) = 1` with `rfl` prints `[tlean] error: lean check rejected`. |
| `2` | Usage or I/O error. Missing arguments print the usage line. For a missing `.lean` file, TLean prints `[tlean] error: cannot open file` and the supplied path on the next line. `-q` and `--quiet` suppress both lines. |

### Check an exported proof

`--check-export` detects legacy text and Lean NDJSON for both files and stdin. To try the pinned Lean exporter from the repository root, run the following in Bash or Zsh.

```sh
set -o pipefail
toolchain=$(cd specs/lean && lean --print-prefix)
LEAN_SYSROOT="$toolchain" "$toolchain/bin/leanexport" Init.Prelude -- Eq.symm \
  | ./build/tlean --check-export -
```

For an existing file, use `./build/tlean --check-export proof.ndjson`. An accepted export returns zero. A malformed, unsupported, or rejected export returns one. Usage and I/O errors return two. See [supported export records and limits](docs/NDJSON.md) before checking a library.

The [Doppio benchmark](docs/BENCHMARK_DOPPIO.md) compares both checkers on the same Lean NDJSON exports in formats 3.1 and 3.2. It includes the raw measurements, rerun commands and details of the two full Prelude exports TLean rejected.

### Build and project documentation

On Linux (x86-64 or AArch64), build from a checkout with Nix flakes enabled.

```sh
nix develop --no-write-lock-file -c make build
./build/tlean --self-test
```

`flake.lock` pins the packages providing Elan, Make, MLIR, and LLVM 23. Elan installs the official Lean version from [lean-toolchain](specs/lean/lean-toolchain) on first use. The build runs the Lean audit, emits MLIR, verifies the LLVM IR, and compiles `build/tlean` locally.

The full `make verify` suite also needs IronTLA and Python 3. See the [contributor checklist](CONTRIBUTING.md) for the required checks.

- [AGENTS.md](AGENTS.md) explains the project rules and required checks.
- [docs/TRUST_MODEL.md](docs/TRUST_MODEL.md) explains what is proved, what is tested, and how to audit the project.
- [docs/TRACEABILITY.md](docs/TRACEABILITY.md) links the specifications to the generated program.
- [docs/LESSONS_LEARNED.md](docs/LESSONS_LEARNED.md) records past mistakes and the checks added to prevent them.
- [PROGRESS.md](PROGRESS.md) keeps a chronological log of completed work.
- [CONTRIBUTING.md](CONTRIBUTING.md), [CHANGELOG.md](CHANGELOG.md), [SECURITY.md](SECURITY.md), and [LICENSE](LICENSE) cover contributing, changes, security, and licensing.
