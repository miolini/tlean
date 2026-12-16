#!/usr/bin/env bash
set -euo pipefail

LLVM_BIN="${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}"
IRONTLA="${IRONTLA:-irontla}"

echo "=== Gate 0: Verify zero hand-written/committed .ll or .mlir ==="
if [ -n "$(git ls-files '*.ll' '*.mlir')" ]; then
  echo "ERROR: .ll or .mlir files are tracked in git!" >&2
  exit 1
fi

echo "=== Gate 1 & 2: Official Lean 4 specs, proofs & namespace-wide Audit.lean ==="
(cd specs/lean && lake build)

echo "=== Gate 3: IronTLA model checking + anti-vacuity (distinct states > 1) + mutant ==="
TLA_OUT="$("$IRONTLA" -config specs/tla/KernelEnvLifecycle.cfg specs/tla/KernelEnvLifecycle.tla)"
echo "$TLA_OUT"
DISTINCT_STATES="$(echo "$TLA_OUT" | sed -nE 's/.* ([0-9]+) distinct states found.*/\1/p' | head -n 1)"
if [ -z "$DISTINCT_STATES" ] || [ "$DISTINCT_STATES" -le 1 ]; then
  echo "ERROR: IronTLA anti-vacuity check failed (distinct states='${DISTINCT_STATES:-empty}')" >&2
  exit 1
fi
echo "[OK] IronTLA anti-vacuity passed ($DISTINCT_STATES distinct states > 1)."
if "$IRONTLA" -config specs/tla/KernelEnvLifecycle_Mutant.cfg specs/tla/KernelEnvLifecycle_Mutant.tla >/dev/null 2>&1; then
  echo "ERROR: IronTLA mutant did not trigger invariant violation!" >&2
  exit 1
fi
echo "[OK] IronTLA mutant violation caught as expected."

echo "=== Gate 4: Deterministic MLIR emission & Spec-SHA256 provenance ==="
./specs/lean/.lake/build/bin/tlean-emit
H1="$(shasum -a 256 generated/tlean_kernel.mlir | awk '{print $1}')"
./specs/lean/.lake/build/bin/tlean-emit
H2="$(shasum -a 256 generated/tlean_kernel.mlir | awk '{print $1}')"
if [ "$H1" != "$H2" ]; then
  echo "ERROR: Nondeterministic MLIR emission ($H1 != $H2)" >&2
  exit 1
fi
while IFS= read -r line; do
  spec_path="$(echo "$line" | awk '{print $3}')"
  spec_hash="$(echo "$line" | awk '{print $4}')"
  actual_hash="$(shasum -a 256 "$spec_path" | awk '{print $1}')"
  if [ "$spec_hash" != "$actual_hash" ]; then
    echo "ERROR: Provenance SHA-256 mismatch for $spec_path ($spec_hash != $actual_hash)" >&2
    exit 1
  fi
  echo "[OK] Verified Spec-SHA256: $spec_path ($spec_hash)"
done < <(grep '^// Spec-SHA256:' generated/tlean_kernel.mlir)
echo "[OK] Deterministic MLIR SHA-256: $H1"

echo "=== Gate 5 & 6: LLVM 23 verification, lowering & native binary ==="
"$LLVM_BIN/mlir-opt" --verify-diagnostics generated/tlean_kernel.mlir \
  --convert-arith-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts \
  -o generated/tlean_kernel.llvm.mlir
"$LLVM_BIN/mlir-translate" --mlir-to-llvmir generated/tlean_kernel.llvm.mlir -o generated/tlean_kernel.ll
"$LLVM_BIN/opt" -passes=verify generated/tlean_kernel.ll -o /dev/null
mkdir -p build
"$LLVM_BIN/clang" -O2 -Wno-override-module -Werror generated/tlean_kernel.ll -o build/tlean

echo "=== Gate 7: Differential tests (build/tlean CLI & Official Lean 4) ==="
run_expect_rc() {
  local expected="$1"
  shift
  set +e
  "$@"
  local actual=$?
  set -e
  if [ "$actual" -ne "$expected" ]; then
    echo "ERROR: '$*' exited $actual, expected $expected" >&2
    exit 1
  fi
}

run_expect_rc 0 ./build/tlean
run_expect_rc 0 ./build/tlean imax0
run_expect_rc 3 ./build/tlean imax32 a
run_expect_rc 0 ./build/tlean commit_ok a b
run_expect_rc 1 ./build/tlean commit_dup a b c
echo "[OK] ./build/tlean differential modes (argc=1..5) matched expected exit codes (0, 0, 3, 0, 1)."

lean -DwarningAsError=true tests/positive/level_and_env.lean
echo "[OK] Official Lean 4 accepted tests/positive/level_and_env.lean"
if lean tests/negative/bad_universe_and_dup.lean >/dev/null 2>&1; then
  echo "ERROR: Official Lean 4 unexpectedly accepted negative test!" >&2
  exit 1
fi
echo "[OK] Official Lean 4 rejected tests/negative/bad_universe_and_dup.lean"

echo "=== ALL SDD GATES PASSED ==="
