# TLean and Doppio on Lean NDJSON exports

Doppio ran faster in **202 of 216 measured pairs** on the 18 files both checkers accepted. The median of those files' paired time ratios was **1.93**. Each file has equal weight in that statistic. Doppio also used less median peak resident memory on all 18. On 5,000 linked theorems, TLean took 2.28 times as long as Doppio in format 3.1 and 2.33 times as long in 3.2 by paired median.

[DIFF-TESTED: Lean 4] On 2026-12-28 the checkers agreed on **22 of 24 inputs**. Doppio accepted all 20 valid files. TLean accepted 18. Both rejected the four invalid proofs. The checkers ran on the same emulated x86-64 Linux machine. These results measure that environment. Native hardware, including EC2, may have a different ranking.

[Fixture manifest](benchmarks/doppio/inputs.csv) | [Raw runs](benchmarks/doppio/runs.csv) | [Per-input statistics](benchmarks/doppio/summary.csv)

## What each checker accepted

Official Lean 4.37.0-rc2 generated format 3.1.0. Lean 4.38.0-rc1 generated 3.2.0. Each version produced the same set of 12 workloads. The original TLean build at `12f01b3` returned 1 on every file. Its rejection of invalid inputs did not distinguish a type error from an unsupported format.

| Input group across both versions | Files | TLean | Doppio |
| --- | ---: | --- | --- |
| Identity, Boolean equality, conjunction, addition, successor | 10 | 10 accepted | 10 accepted |
| Chains of 100, 1,000 and 5,000 theorems | 6 | 6 accepted | 6 accepted |
| Selected `Init.Prelude` declarations | 2 | 2 accepted | 2 accepted |
| Complete `Init.Prelude` | 2 | 2 rejected | 2 accepted |
| Wrong proof body and wrong arithmetic result | 4 | 4 rejected | 4 rejected |

TLean's first rejected declaration in both full exports was `USize.size_eq`. It occurs at line 6,359 in 3.1 and line 6,367 in 3.2. TLean also rejected its standalone 3.1 export. Separate 3.1 exports of reflexivity on `18446744073709551616` and `2^4 = 16` passed. The power equalities for exponents 32 and 64 failed. These observations isolate a limitation of checking the proof beyond reading the large literal. They do not establish a unique cause of the failure. The full modules also contain declaration kinds outside [TLean's supported subset](NDJSON.md).

A separate untimed 3.1 check compared eight numeral cases. Both checkers accepted five valid files, including a 60-digit value and repeated representations of the same number. Both rejected equating `2^64` to zero, `2^64 + 1`, or `2^65`. These files are separate from the 24-input comparison. The TLean regressions are in [tests/cli_ndjson.sh](../tests/cli_ndjson.sh).

## Timings on accepted files

Each row summarizes 12 measured pairs. Times and peak resident sizes are medians for each checker. The paired ratio is TLean time divided by Doppio time within a pair, then summarized by the median. Dividing the two displayed time medians can give a different result. A ratio above one favors Doppio. Q1 to Q3 covers the middle half of the paired ratios.

| Workload | NDJSON | TLean ms | Doppio ms | Paired ratio | Q1 to Q3 | TLean MiB | Doppio MiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Implication | 3.1 | 359.92 | 363.60 | 1.011 | 0.930 to 1.113 | 52.89 | 46.32 |
| Implication | 3.2 | 408.92 | 390.41 | 1.052 | 0.924 to 1.125 | 52.89 | 46.32 |
| Boolean reflexivity | 3.1 | 663.05 | 340.53 | 2.000 | 1.927 to 2.088 | 98.12 | 46.42 |
| Boolean reflexivity | 3.2 | 648.49 | 368.42 | 1.964 | 1.784 to 2.075 | 96.11 | 46.43 |
| Conjunction | 3.1 | 600.22 | 356.07 | 1.727 | 1.582 to 1.786 | 87.95 | 48.68 |
| Conjunction | 3.2 | 598.34 | 341.86 | 1.765 | 1.645 to 1.880 | 87.86 | 48.68 |
| Increment | 3.1 | 731.11 | 368.86 | 1.909 | 1.736 to 1.987 | 105.83 | 51.39 |
| Increment | 3.2 | 822.58 | 399.26 | 2.023 | 1.790 to 2.225 | 106.23 | 51.38 |
| Addition | 3.1 | 745.36 | 372.23 | 2.106 | 1.736 to 2.247 | 112.94 | 51.50 |
| Addition | 3.2 | 790.65 | 362.47 | 2.163 | 1.999 to 2.308 | 112.73 | 51.38 |
| Prelude subset | 3.1 | 729.68 | 377.97 | 2.012 | 1.875 to 2.145 | 109.59 | 52.32 |
| Prelude subset | 3.2 | 731.07 | 377.10 | 1.960 | 1.713 to 2.106 | 108.69 | 52.34 |
| 100 theorems | 3.1 | 459.44 | 347.33 | 1.260 | 1.167 to 1.346 | 63.41 | 47.34 |
| 100 theorems | 3.2 | 476.33 | 413.71 | 1.278 | 1.099 to 1.327 | 63.35 | 47.34 |
| 1,000 theorems | 3.1 | 651.69 | 388.71 | 1.642 | 1.409 to 1.738 | 71.07 | 54.60 |
| 1,000 theorems | 3.2 | 594.25 | 467.33 | 1.313 | 1.085 to 1.388 | 71.02 | 54.59 |
| 5,000 theorems | 3.1 | 1318.19 | 543.37 | 2.275 | 1.916 to 2.744 | 83.98 | 61.38 |
| 5,000 theorems | 3.2 | 1248.02 | 594.81 | 2.332 | 2.111 to 2.613 | 83.55 | 61.38 |

For the implication proof, the interquartile range includes one in both formats. The remaining 16 rows have Q1 above one. Doppio ran faster in all 24 pairs of the 5,000-theorem workload.

Startup and operating system work matter here. Across the 216 accepted runs per checker, the median fraction of child CPU time charged to the guest kernel was 95.4% for TLean and 95.0% for Doppio. This fraction is system time divided by the sum of system and user time per run. Avoid extrapolating these process timings to proof checking alone or to a native AWS instance.

The [summary CSV](benchmarks/doppio/summary.csv) also lists the unsuccessful runs. Its ratio fields are empty when either checker returned a nonzero exit. In particular, TLean stopped early on the complete Prelude files.

## Environment and scope

* The host was an Apple M2 Pro with 32 GiB RAM on macOS 27.3. QEMU 10.2.1 used the q35 machine, TCG, one x86-64 virtual CPU with the max model and 21,504 MiB RAM. The isolated guest ran Linux 6.12.115-0-virt with networking disabled.
* TLean 0.1.6 at `dcd3e0df99611063e357c173ce596a4c8c45dad2` used the checked LLVM IR for this change. [VERIFIED-IR: LLVM 23] Clang 23.1.7 targeted `x86_64-linux-gnu` with `-O2` and LLD 23.1.4 linked a static binary using the Debian Bookworm x86-64 libraries. The MLIR SHA-256 is `a55317946f99d376ba2d563db73dfa560904115182e164bd038048b3ac2d9c77`. The timed executable SHA-256 is `d3cb27a261cd946c5db0503d1739e3d2cdf6ba117a7157a4df8d2841bdc50172`.
* [Doppio](https://leanprover.github.io/doppio/) used the published static Linux x86-64 executable at revision [`83734e6`](https://github.com/leanprover/doppio/tree/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47). The SHA-256 is `ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa`. An untimed run checked the printed verdict and exit code for each file. Both native arm64 TLean stages, reading files and standard input, produced the same outcomes as the measured TLean binary.
* The checkers have different coverage and assurance claims. Agreement on a finite corpus demonstrates observed behavior only. The test does not compare the strength of their respective correctness arguments. See the [Doppio project description](https://github.com/leanprover/doppio/blob/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47/README.md) and the [TLean trust model](TRUST_MODEL.md).

## Reproduce the comparison

The [Doppio project](https://github.com/leanprover/doppio/blob/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47/README.md) supplies an x86-64 Linux executable. Run both checkers on the same x86-64 Linux host. Use the project toolchain to run `make verify` first. TLean needs roughly 16 GiB of available virtual address space for the export arena. The scripts use Python 3.9 or newer. The benchmark scripts only prepare fixtures, launch executables and summarize timings. Neither checker calls the other.

```sh
set -eu
root=$PWD
work=$(mktemp -d)
rev=83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47
url="https://raw.githubusercontent.com/leanprover/doppio/$rev/checker/bin/doppio"
curl -fsSL "$url" -o "$work/doppio"
echo "ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa  $work/doppio" | sha256sum -c -
chmod +x "$work/doppio"
bash tests/benchmark/prepare.sh "$work/bench37"
LEAN_BIN="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.38.0-rc1 lean --print-prefix)/bin" \
  bash tests/benchmark/prepare.sh "$work/bench38"
python3 tests/benchmark/manifest.py "$work/bench37" "$work/bench38" > "$work/inputs.csv"
cmp docs/benchmarks/doppio/inputs.csv "$work/inputs.csv"
PAIRS=12 python3 tests/benchmark/run.py "$root/build/tlean" "$work/doppio" \
  "$work/bench37" "$work/bench38" > "$work/runs.csv"
python3 tests/benchmark/summarize.py "$work/runs.csv"
```

The second corpus needs a separate Lean 4.38.0-rc1 installation. To run only the pinned version, omit that preparation command and the `bench38` arguments, and compare just the `bench37` rows of the manifest. The native commands are `tlean --check-export FILE` and `doppio FILE`. For a direct replay, use the [fixture manifest](benchmarks/doppio/inputs.csv) to check file hashes before timing. A different toolchain or export order may produce different bytes.

## How the measurements work

* Lean compiles the fixtures and exports their dependencies before timing. The timed processes receive paths to the exact same files. Both use default checker settings. Each launch gets a fresh process with output redirected to the null device. Files stay in the guest's in-memory filesystem.
* The harness performs two warm-up pairs followed by 12 measured pairs per input. The order alternates each pair, with the two possible starting orders also alternating across inputs. Each pair runs sequentially. Wall time runs from immediately before process creation through exit. It includes startup, reading and checking.
* The CSV records Linux monotonic elapsed nanoseconds and `wait4` user time, system time and peak resident KiB per child. The table gives median wall time and median per-process peak RSS. The ratio is the median of each pair's TLean time divided by Doppio time. A ratio below one favors TLean. Q1 and Q3 are the inclusive 25th and 75th percentiles of the paired ratios. They describe variation across runs. Only pairs with two successful exits have a ratio.
* The theorem chains use `prelude`, start with the identity proof, and have each subsequent theorem apply its predecessor. They deliberately repeat one shape at increasing sizes. The library subset requests 20 named constants from `Init.Prelude` and includes their dependencies, giving 32 declaration records. The full module is separate.
* The negative controls replace the proof of the identity theorem with a sort, or change the result of `1 + 1 = 2` to `3` while preserving the proof. Those changes affect only temporary copies of elementary exports. Rejection is measured separately. No mismatched verdict counts as a speedup.
