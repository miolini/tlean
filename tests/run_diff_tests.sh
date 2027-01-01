#!/usr/bin/env bash
set -euo pipefail

if [ -z "${LLVM_BIN:-}" ]; then
  for d in /opt/homebrew/opt/llvm/bin /usr/local/opt/llvm/bin /usr/lib/llvm-23/bin; do
    if [ -x "$d/mlir-opt" ]; then
      LLVM_BIN="$d"
      break
    fi
  done
  if [ -z "${LLVM_BIN:-}" ] && command -v mlir-opt >/dev/null 2>&1; then
    LLVM_BIN="$(dirname "$(command -v mlir-opt)")"
  fi
fi
if [ -z "${LLVM_BIN:-}" ] || [ ! -x "$LLVM_BIN/mlir-opt" ]; then
  echo "ERROR: LLVM_BIN/mlir-opt not found. Set LLVM_BIN to your LLVM/MLIR 23 bin directory." >&2
  exit 1
fi
IRONTLA="${IRONTLA:-irontla}"

echo "=== Gate 0: Verify zero hand-written/committed .ll or .mlir ==="
if [ -n "$(git ls-files '*.ll' '*.mlir')" ]; then
  echo "ERROR: .ll or .mlir files are tracked in git!" >&2
  exit 1
fi

echo "=== Gate 0b: Law 7 Unicode dash check (no em-dash/en-dash) ==="
python3 -c '
import glob, sys
paths = sorted(
  glob.glob("AGENTS.md")
  + glob.glob("README.md")
  + glob.glob("Makefile")
  + glob.glob("CONTRIBUTING.md")
  + glob.glob("SECURITY.md")
  + glob.glob("CHANGELOG.md")
  + glob.glob(".github/workflows/*.yml")
  + glob.glob("docs/*.md")
  + glob.glob("specs/lean/Titanium/**/*.lean", recursive=True)
  + glob.glob("specs/tla/*.tla")
  + glob.glob("tests/**/*", recursive=True)
)
bad = []
for p in paths:
  try:
    text = open(p, encoding="utf-8").read()
  except IsADirectoryError:
    continue
  for i, line in enumerate(text.splitlines(), 1):
    if "\u2014" in line or "\u2013" in line:
      bad.append(f"{p}:{i}")
if bad:
  print("ERROR: Unicode em-dash/en-dash found in: " + ", ".join(bad), file=sys.stderr)
  sys.exit(1)
'
echo "[OK] Zero Unicode dashes in tracked docs, specs, CI, and tests."

echo "=== Gate 0c: Law 4 portable path check (no hardcoded /Users/ or /home/) ==="
python3 -c '
import subprocess, sys
files = subprocess.check_output(["git", "ls-files"], text=True).splitlines()
bad = []
for p in files:
  if p in ("AGENTS.md", "PROGRESS.md", "docs/TRUST_MODEL.md", "tests/run_diff_tests.sh", ".github/workflows/ci.yml"):
    continue
  try:
    text = open(p, encoding="utf-8").read()
  except (IsADirectoryError, UnicodeDecodeError):
    continue
  for i, line in enumerate(text.splitlines(), 1):
    if "/Users/" in line or "/home/" in line:
      bad.append(f"{p}:{i}")
if bad:
  print("ERROR: Hardcoded /Users/ or /home/ path found in: " + ", ".join(bad), file=sys.stderr)
  sys.exit(1)
'
echo "[OK] Zero hardcoded machine-specific paths in tracked files."

echo "=== Gate 1 & 2: Official Lean 4 specs, proofs & namespace-wide Audit.lean ==="
(cd specs/lean && lake build)

echo "=== Gate 3: IronTLA model checking + anti-vacuity (distinct states > 1) + mutants ==="
check_tla_spec() {
  local cfg="$1"
  local tla="$2"
  local mutant_cfg="$3"
  local mutant_tla="$4"
  local out
  if ! out="$("$IRONTLA" -config "$cfg" "$tla")"; then
    printf '%s\n' "$out" >&2
    echo "ERROR: IronTLA failed on $tla with $cfg" >&2
    exit 1
  fi
  echo "$out"
  local distinct
  distinct="$(echo "$out" | sed -nE 's/.* ([0-9]+) distinct states found.*/\1/p' | head -n 1)"
  if [ -z "$distinct" ] || [ "$distinct" -le 1 ]; then
    echo "ERROR: IronTLA anti-vacuity failed for $tla (distinct states='${distinct:-empty}')" >&2
    exit 1
  fi
  echo "[OK] IronTLA anti-vacuity passed for $tla ($distinct distinct states > 1)."
  if "$IRONTLA" -config "$mutant_cfg" "$mutant_tla" >/dev/null 2>&1; then
    echo "ERROR: IronTLA mutant $mutant_tla did not trigger violation!" >&2
    exit 1
  fi
  echo "[OK] IronTLA mutant $mutant_tla caught as expected."
}

check_tla_spec \
  specs/tla/KernelEnvLifecycle.cfg specs/tla/KernelEnvLifecycle.tla \
  specs/tla/KernelEnvLifecycle_Mutant.cfg specs/tla/KernelEnvLifecycle_Mutant.tla

check_tla_spec \
  specs/tla/ParallelTypeChecker.cfg specs/tla/ParallelTypeChecker.tla \
  specs/tla/ParallelTypeChecker_Mutant.cfg specs/tla/ParallelTypeChecker_Mutant.tla

check_tla_spec \
  specs/tla/InductiveKernelSafety.cfg specs/tla/InductiveKernelSafety.tla \
  specs/tla/InductiveKernelSafety_Mutant.cfg specs/tla/InductiveKernelSafety_Mutant.tla

check_tla_spec \
  specs/tla/ExprArenaSafety.cfg specs/tla/ExprArenaSafety.tla \
  specs/tla/ExprArenaSafety_Mutant.cfg specs/tla/ExprArenaSafety_Mutant.tla

check_tla_spec \
  specs/tla/DeclRetention.cfg specs/tla/DeclRetention.tla \
  specs/tla/DeclRetention_Mutant.cfg specs/tla/DeclRetention.tla

mkdir -p generated
if "$IRONTLA" -config specs/tla/DeclRetention_Scope_Mutant.cfg specs/tla/DeclRetention.tla >generated/decl_scope_mutant.log 2>&1 ||
   ! grep -q 'Invariant ScopePreserved is violated' generated/decl_scope_mutant.log; then
  echo "ERROR: the scope-copy mutant must violate ScopePreserved" >&2
  exit 1
fi
echo "[OK] IronTLA detected the omitted scope copy."

if "$IRONTLA" -config specs/tla/DeclRetention_Bound_Mutant.cfg specs/tla/DeclRetention.tla >generated/decl_bound_mutant.log 2>&1 ||
   ! grep -q 'Invariant BoundPreserved is violated' generated/decl_bound_mutant.log; then
  echo "ERROR: the omitted constant bound must violate BoundPreserved" >&2
  exit 1
fi
echo "[OK] IronTLA detected the omitted constant bound."

check_tla_spec \
  specs/tla/StringPool.cfg specs/tla/StringPool.tla \
  specs/tla/StringPool_Mutant.cfg specs/tla/StringPool.tla

check_tla_spec \
  specs/tla/ExtensionRegistry.cfg specs/tla/ExtensionRegistry.tla \
  specs/tla/ExtensionRegistry_Mutant.cfg specs/tla/ExtensionRegistry.tla

check_tla_spec \
  specs/tla/InstanceHeadSafety.cfg specs/tla/InstanceHeadSafety.tla \
  specs/tla/InstanceHeadSafety_Mutant.cfg specs/tla/InstanceHeadSafety.tla

if "$IRONTLA" -config specs/tla/InstanceHeadSafety_Mutant.cfg specs/tla/InstanceHeadSafety.tla >generated/instance_mutant.log 2>&1 ||
   ! grep -q 'Invariant NoStaleHead is violated' generated/instance_mutant.log; then
  echo "ERROR: instance slot reuse must expose missing invalidation" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/RewriteIsolation.cfg specs/tla/RewriteIsolation.tla \
  specs/tla/RewriteIsolation_Mutant.cfg specs/tla/RewriteIsolation.tla

if "$IRONTLA" -config specs/tla/RewriteIsolation_Mutant.cfg specs/tla/RewriteIsolation.tla >generated/rewrite_isolation_mutant.log 2>&1 ||
   ! grep -q 'Invariant ProbeKept is violated' generated/rewrite_isolation_mutant.log; then
  echo "ERROR: nested search must expose an aliased rewrite buffer" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/BindingAlias.cfg specs/tla/BindingAlias.tla \
  specs/tla/BindingAlias_Mutant.cfg specs/tla/BindingAlias.tla

if "$IRONTLA" -config specs/tla/BindingAlias_Mutant.cfg specs/tla/BindingAlias.tla >generated/binding_alias_mutant.log 2>&1 ||
   ! grep -q 'Invariant ValuePreserved is violated' generated/binding_alias_mutant.log; then
  echo "ERROR: nested bindings must expose aliased local slots" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/LevelListReuse.cfg specs/tla/LevelListReuse.tla \
  specs/tla/LevelListReuse_Mutant.cfg specs/tla/LevelListReuse.tla

if "$IRONTLA" -config specs/tla/LevelListReuse_Mutant.cfg specs/tla/LevelListReuse.tla >generated/level_list_mutant.log 2>&1 ||
   ! grep -q 'Invariant Payload is violated' generated/level_list_mutant.log; then
  echo "ERROR: a cache hit with a different list tail must violate Payload" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/NestedProduct.cfg specs/tla/NestedProduct.tla \
  specs/tla/NestedProduct_Mutant.cfg specs/tla/NestedProduct.tla
if "$IRONTLA" -config specs/tla/NestedProduct_Mutant.cfg specs/tla/NestedProduct.tla >generated/nested_product_mutant.log 2>&1 ||
   ! grep -q 'Invariant ProductEvidence is violated' generated/nested_product_mutant.log; then
  echo "ERROR: missing nested product constructor premise" >&2
  exit 1
fi
check_tla_spec \
  specs/tla/RelationBlock.cfg specs/tla/RelationBlock.tla \
  specs/tla/RelationBlock_Mutant.cfg specs/tla/RelationBlock.tla
if "$IRONTLA" -config specs/tla/RelationBlock_Mutant.cfg specs/tla/RelationBlock.tla >generated/relation_block_mutant.log 2>&1 ||
   ! grep -q 'Invariant ExactCalls is violated' generated/relation_block_mutant.log; then
  echo "ERROR: missing relation equation check" >&2
  exit 1
fi
check_tla_spec \
  specs/tla/SymbolSlots.cfg specs/tla/SymbolSlots.tla \
  specs/tla/SymbolSlots_Mutant.cfg specs/tla/SymbolSlots.tla
if "$IRONTLA" -config specs/tla/SymbolSlots_Mutant.cfg specs/tla/SymbolSlots.tla >generated/symbol_slots_mutant.log 2>&1 ||
   ! grep -q 'Invariant RoundTrip is violated' generated/symbol_slots_mutant.log; then
  echo "ERROR: name slots lost their inverse" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/DeclarationCopy.cfg specs/tla/DeclarationCopy.tla \
  specs/tla/DeclarationCopy_Mutant.cfg specs/tla/DeclarationCopy.tla
if "$IRONTLA" -config specs/tla/DeclarationCopy_Mutant.cfg specs/tla/DeclarationCopy.tla >generated/declaration_copy_mutant.log 2>&1 ||
   ! grep -q 'Invariant ExactCopy is violated' generated/declaration_copy_mutant.log; then
  echo "ERROR: mismatched copy was not detected" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/BoolClaim.cfg specs/tla/BoolClaim.tla \
  specs/tla/BoolClaim_Mutant.cfg specs/tla/BoolClaim.tla
if "$IRONTLA" -config specs/tla/BoolClaim_Mutant.cfg specs/tla/BoolClaim.tla >generated/bool_claim_mutant.log 2>&1 ||
   ! grep -q 'Invariant CheckedRefl is violated' generated/bool_claim_mutant.log; then
  echo "ERROR: unchecked Boolean claim was not detected" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/LetTrial.cfg specs/tla/LetTrial.tla \
  specs/tla/LetTrial_Mutant.cfg specs/tla/LetTrial.tla
if "$IRONTLA" -config specs/tla/LetTrial_Mutant.cfg specs/tla/LetTrial.tla >generated/let_trial_mutant.log 2>&1 ||
   ! grep -q 'Invariant LetScope is violated' generated/let_trial_mutant.log; then
  echo "ERROR: let inference leaked a binder" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/LiteralZero.cfg specs/tla/LiteralZero.tla \
  specs/tla/LiteralZero_Mutant.cfg specs/tla/LiteralZero.tla
if "$IRONTLA" -config specs/tla/LiteralZero_Mutant.cfg specs/tla/LiteralZero.tla >generated/literal_zero_mutant.log 2>&1 ||
   ! grep -q 'Invariant ExactText is violated' generated/literal_zero_mutant.log; then
  echo "ERROR: Literal comparison stopped at an embedded zero" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/BranchTrial.cfg specs/tla/BranchTrial.tla \
  specs/tla/BranchTrial_Mutant.cfg specs/tla/BranchTrial.tla
if "$IRONTLA" -config specs/tla/BranchTrial_Mutant.cfg specs/tla/BranchTrial.tla >generated/branch_trial_mutant.log 2>&1 ||
   ! grep -q 'Invariant SameLive is violated' generated/branch_trial_mutant.log; then
  echo "ERROR: Branch trial mutation ignored the second result" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/ProofTrial.cfg specs/tla/ProofTrial.tla \
  specs/tla/ProofTrial_Mutant.cfg specs/tla/ProofTrial.tla
if "$IRONTLA" -config specs/tla/ProofTrial_Mutant.cfg specs/tla/ProofTrial.tla >generated/proof_trial_mutant.log 2>&1 ||
   ! grep -q 'Invariant ProofEvidence is violated' generated/proof_trial_mutant.log; then
  echo "ERROR: Proof trial mutation ignored type equality" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/LiteralSuffix.cfg specs/tla/LiteralSuffix.tla \
  specs/tla/LiteralSuffix_Mutant.cfg specs/tla/LiteralSuffix.tla
if "$IRONTLA" -config specs/tla/LiteralSuffix_Mutant.cfg specs/tla/LiteralSuffix.tla >generated/literal_suffix_mutant.log 2>&1 ||
   ! grep -q 'Invariant CheckedSuffix is violated' generated/literal_suffix_mutant.log; then
  echo "ERROR: A failed list cell must prevent literal publication" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/RebuildProbe.cfg specs/tla/RebuildProbe.tla \
  specs/tla/RebuildProbe_Mutant.cfg specs/tla/RebuildProbe.tla
if "$IRONTLA" -config specs/tla/RebuildProbe_Mutant.cfg specs/tla/RebuildProbe.tla >generated/rebuild_probe_mutant.log 2>&1 ||
   ! grep -q 'Invariant ExactReuse is violated' generated/rebuild_probe_mutant.log; then
  echo "ERROR: A hash collision must not certify expression identity" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/MemoRows.cfg specs/tla/MemoRows.tla \
  specs/tla/MemoRows_Mutant.cfg specs/tla/MemoRows.tla
if "$IRONTLA" -config specs/tla/MemoRows_Mutant.cfg specs/tla/MemoRows.tla >generated/memo_rows_mutant.log 2>&1 ||
   ! grep -q 'Invariant OwnRow is violated' generated/memo_rows_mutant.log; then
  echo "ERROR: Truncated cache stride must violate OwnRow" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/SpineReplay.cfg specs/tla/SpineReplay.tla \
  specs/tla/SpineReplay_Mutant.cfg specs/tla/SpineReplay.tla
if "$IRONTLA" -config specs/tla/SpineReplay_Mutant.cfg specs/tla/SpineReplay.tla >generated/spine_replay_mutant.log 2>&1 ||
   ! grep -q 'Invariant OuterOrder is violated' generated/spine_replay_mutant.log; then
  echo "ERROR: Reverse application order must violate OuterOrder" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/PackedMagnitudes.cfg specs/tla/PackedMagnitudes.tla \
  specs/tla/PackedMagnitudes_Mutant.cfg specs/tla/PackedMagnitudes.tla
if "$IRONTLA" -config specs/tla/PackedMagnitudes_Mutant.cfg specs/tla/PackedMagnitudes.tla >generated/packed_mutant.log 2>&1 ||
   ! grep -q 'Invariant ExactValue is violated' generated/packed_mutant.log; then
  echo "ERROR: a partial record match must violate ExactValue" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/BitwiseGate.cfg specs/tla/BitwiseGate.tla \
  specs/tla/BitwiseGate_Mutant.cfg specs/tla/BitwiseGate.tla
if "$IRONTLA" -config specs/tla/BitwiseGate_Mutant.cfg specs/tla/BitwiseGate.tla >generated/bit_gate_mutant.log 2>&1 ||
   ! grep -q 'Invariant AllChecked is violated' generated/bit_gate_mutant.log; then
  echo "ERROR: bypassing the right zero case must violate AllChecked" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/LimbScratch.cfg specs/tla/LimbScratch.tla \
  specs/tla/LimbScratch_Mutant.cfg specs/tla/LimbScratch.tla
if "$IRONTLA" -config specs/tla/LimbScratch_Mutant.cfg specs/tla/LimbScratch.tla >generated/limb_scratch_mutant.log 2>&1 ||
   ! grep -q 'Invariant Separate is violated' generated/limb_scratch_mutant.log; then
  echo "ERROR: a write to a live operand must violate Separate" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/MagnitudeRuns.cfg specs/tla/MagnitudeRuns.tla \
  specs/tla/MagnitudeRuns_Mutant.cfg specs/tla/MagnitudeRuns.tla
if "$IRONTLA" -config specs/tla/MagnitudeRuns_Mutant.cfg specs/tla/MagnitudeRuns.tla >generated/magnitude_mutant.log 2>&1 ||
   ! grep -q 'Invariant ExactHit is violated' generated/magnitude_mutant.log; then
  echo "ERROR: matching a different limb must violate ExactHit" >&2
  exit 1
fi

check_tla_stall() {
  local model="$1"
  local property="$2"
  local log="generated/${model}_stall.log"
  local status=0
  "$IRONTLA" -config "specs/tla/${model}_Stall.cfg" "specs/tla/$model.tla" >"$log" 2>&1 || status=$?
  if [ "$status" -ne 13 ] ||
     ! grep -Fq "Temporal properties $property were violated" "$log" ||
     ! grep -qE ' ([2-9]|[1-9][0-9]+) distinct states found' "$log"; then
    cat "$log" >&2
    echo "ERROR: $model must detect a scheduler that never takes another step" >&2
    exit 1
  fi
  echo "[OK] IronTLA detected stalled progress in $model ($property)."
}

check_tla_stall SpineReplay Done
check_tla_stall MemoRows Complete

check_tla_spec \
  specs/tla/StreamRelease.cfg specs/tla/StreamRelease.tla \
  specs/tla/StreamRelease_Mutant.cfg specs/tla/StreamRelease.tla
if "$IRONTLA" -config specs/tla/StreamRelease_Mutant.cfg specs/tla/StreamRelease.tla >generated/release_mutant.log 2>&1 ||
   ! grep -q 'Invariant NoReleasedHit is violated' generated/release_mutant.log; then
  echo "ERROR: using a previous binder stamp after release must violate NoReleasedHit" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/HeadBudget.cfg specs/tla/HeadBudget.tla \
  specs/tla/HeadBudget_Mutant.cfg specs/tla/HeadBudget.tla

if "$IRONTLA" -config specs/tla/HeadBudget_Mutant.cfg specs/tla/HeadBudget.tla >generated/head_budget_mutant.log 2>&1 ||
   ! grep -q 'Invariant PartialBudget is violated' generated/head_budget_mutant.log; then
  echo "ERROR: an unmarked partial child hit must violate PartialBudget" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/ConversionContext.cfg specs/tla/ConversionContext.tla \
  specs/tla/ConversionContext_Mutant.cfg specs/tla/ConversionContext.tla

mkdir -p generated
if "$IRONTLA" -config specs/tla/ConversionContext_Mutant.cfg specs/tla/ConversionContext.tla >generated/binder_mutant.log 2>&1 ||
   ! grep -q 'Invariant NoSiblingReuse is violated' generated/binder_mutant.log; then
  echo "ERROR: equal depth in sibling contexts must violate NoSiblingReuse" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/TypeMemoLifetime.cfg specs/tla/TypeMemoLifetime.tla \
  specs/tla/TypeMemoLifetime_Mutant.cfg specs/tla/TypeMemoLifetime.tla

if "$IRONTLA" -config specs/tla/TypeMemoLifetime_Mutant.cfg specs/tla/TypeMemoLifetime.tla >generated/type_memo_mutant.log 2>&1 ||
   ! grep -q 'Invariant NoStaleHit is violated' generated/type_memo_mutant.log; then
  echo "ERROR: leaving a stale type memo active must violate NoStaleHit" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/HoleContext.cfg specs/tla/HoleContext.tla \
  specs/tla/HoleContext_Mutant.cfg specs/tla/HoleContext.tla
check_tla_spec \
  specs/tla/ExportCheckerSafety.cfg specs/tla/ExportCheckerSafety.tla \
  specs/tla/ExportCheckerSafety_Mutant.cfg specs/tla/ExportCheckerSafety_Mutant.tla

check_tla_spec \
  specs/tla/NativeKernelSafety.cfg specs/tla/NativeKernelSafety.tla \
  specs/tla/NativeKernelSafety_Mutant.cfg specs/tla/NativeKernelSafety_Mutant.tla

check_tla_spec \
  specs/tla/SelfHostSafety.cfg specs/tla/SelfHostSafety.tla \
  specs/tla/SelfHostSafety_Mutant.cfg specs/tla/SelfHostSafety_Mutant.tla

check_tla_spec \
  specs/tla/ElaboratorSafety.cfg specs/tla/ElaboratorSafety.tla \
  specs/tla/ElaboratorSafety_Mutant.cfg specs/tla/ElaboratorSafety_Mutant.tla

check_tla_spec \
  specs/tla/NDJsonStream.cfg specs/tla/NDJsonStream.tla \
  specs/tla/NDJsonStream_Mutant.cfg specs/tla/NDJsonStream.tla

if "$IRONTLA" -config specs/tla/NDJsonStream_Mutant.cfg specs/tla/NDJsonStream.tla > generated/ndjson_mutant.log 2>&1 ||
   ! grep -q 'Invariant Acceptance is violated' generated/ndjson_mutant.log; then
  echo "ERROR: the stream mutant must accept a previously failed input" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/NDJsonBuffer.cfg specs/tla/NDJsonBuffer.tla \
  specs/tla/NDJsonBuffer_Mutant.cfg specs/tla/NDJsonBuffer.tla

if "$IRONTLA" -config specs/tla/NDJsonBuffer_Mutant.cfg specs/tla/NDJsonBuffer.tla > generated/buffer_mutant.log 2>&1 ||
   ! grep -q 'Invariant NoByteLost is violated' generated/buffer_mutant.log; then
  echo "ERROR: discarding a byte must violate NoByteLost" >&2
  exit 1
fi

check_tla_spec \
  specs/tla/ExportHeap.cfg specs/tla/ExportHeap.tla \
  specs/tla/ExportHeap_Mutant.cfg specs/tla/ExportHeap.tla

if "$IRONTLA" -config specs/tla/ExportHeap_Mutant.cfg specs/tla/ExportHeap.tla > generated/heap_mutant.log 2>&1 ||
   ! grep -q 'Invariant CanRead is violated' generated/heap_mutant.log; then
  echo "ERROR: reading without an export heap must violate CanRead" >&2
  exit 1
fi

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
for spec in specs/lean/Titanium/Kernel/*.lean specs/tla/*.tla \
  specs/lean/Titanium/Codegen/MLIR.lean specs/lean/Titanium/Codegen/KernelLower.lean \
  specs/lean/Titanium/Codegen/SelfHostEvalLower.lean specs/lean/Titanium/Codegen/ExportLower.lean \
  specs/lean/Titanium/Frontend/NDJson.lean specs/lean/Titanium/Codegen/NDJsonLower.lean; do
  case "$spec" in
    *_Mutant.tla) continue ;;
  esac
  if ! grep -q "^// Spec-SHA256: $spec " generated/tlean_kernel.mlir; then
    echo "ERROR: Missing Spec-SHA256 provenance header for $spec" >&2
    exit 1
  fi
done
echo "[OK] Provenance verified for kernel, NDJSON and non-mutant TLA+ specs."
echo "[OK] Deterministic MLIR SHA-256: $H1"
python3 -c '
import sys
text = open("generated/tlean_kernel.mlir", encoding="utf-8").read()
for i, line in enumerate(text.splitlines(), 1):
  if "\u2014" in line or "\u2013" in line:
    print(f"ERROR: Unicode dash in generated/tlean_kernel.mlir:{i}", file=sys.stderr)
    sys.exit(1)
'
echo "[OK] Zero Unicode dashes in generated/tlean_kernel.mlir."

echo "=== Gate 5 & 6: LLVM 23 verification, lowering & native binary ==="
"$LLVM_BIN/mlir-opt" --verify-diagnostics generated/tlean_kernel.mlir \
  --convert-scf-to-cf --convert-cf-to-llvm --convert-arith-to-llvm \
  --finalize-memref-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts \
  -o generated/tlean_kernel.llvm.mlir
"$LLVM_BIN/mlir-translate" --mlir-to-llvmir generated/tlean_kernel.llvm.mlir -o generated/tlean_kernel.ll
"$LLVM_BIN/opt" -passes=verify generated/tlean_kernel.ll -o /dev/null
mkdir -p build
"${TLEAN_IR_CLANG:-$LLVM_BIN/clang}" -O2 -Wno-override-module -Werror -c generated/tlean_kernel.ll -o build/tlean.o
"$LLVM_BIN/clang" -Werror build/tlean.o -o build/tlean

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

run_expect_rc 2 ./build/tlean >/dev/null
run_expect_rc 0 ./build/tlean --internal-diff imax0
run_expect_rc 3 ./build/tlean --internal-diff imax32
run_expect_rc 0 ./build/tlean --internal-diff commit_ok
run_expect_rc 1 ./build/tlean --internal-diff commit_dup
run_expect_rc 1 ./build/tlean --internal-diff sort0
run_expect_rc 0 ./build/tlean --internal-diff forall_prop
run_expect_rc 1 ./build/tlean --internal-diff or_to_type
run_expect_rc 0 ./build/tlean --internal-diff proof_irrel
run_expect_rc 2 ./build/tlean --internal-diff unknown_mode >/dev/null
echo "[OK] ./build/tlean --internal-diff modes matched expected exit codes (0, 3, 0, 1, 1, 0, 1, 0; invalid=2)."

run_expect_stdin_rc() {
  local expected="$1"
  local bc_file="$2"
  set +e
  ./build/tlean --check-tkbc - < "$bc_file" >/dev/null
  local actual=$?
  set -e
  if [ "$actual" -ne "$expected" ]; then
    echo "ERROR: './build/tlean --check-tkbc - < $bc_file' exited $actual, expected $expected" >&2
    exit 1
  fi
}

run_expect_stdin_rc 0 generated/tests/valid_level_imax.tkbc
run_expect_stdin_rc 0 generated/tests/valid_env_ind.tkbc
run_expect_stdin_rc 0 generated/tests/valid_proof_irrel.tkbc
run_expect_stdin_rc 1 generated/tests/reject_dup_commit.tkbc
run_expect_stdin_rc 1 generated/tests/reject_unsound_large_elim.tkbc
run_expect_stdin_rc 1 generated/tests/reject_stack_underflow.tkbc
echo "[OK] ./build/tlean shared-input .tkbc bytecode VM (argc=10, stdin) matched Lean 4 Bytecode.runBytecodeBytes (0, 0, 0, 1, 1, 1)."

run_expect_arena_stdin_rc() {
  local expected="$1"
  local tebc_file="$2"
  set +e
  ./build/tlean --check-tebc - < "$tebc_file" >/dev/null
  local actual=$?
  set -e
  if [ "$actual" -ne "$expected" ]; then
    echo "ERROR: './build/tlean --check-tebc - < $tebc_file' exited $actual, expected $expected" >&2
    exit 1
  fi
}

run_expect_arena_stdin_rc 0 generated/tests/arena_sort0.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_impred_prop.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_beta_id.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_zeta_let.tebc
run_expect_arena_stdin_rc 1 generated/tests/arena_reject_non_fn_app.tebc
run_expect_arena_stdin_rc 1 generated/tests/arena_reject_dom_mismatch.tebc
run_expect_arena_stdin_rc 1 generated/tests/arena_reject_unbound_bvar.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_whnf_dom_beta.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_const_app.tebc
run_expect_arena_stdin_rc 1 generated/tests/arena_reject_binder_forge.tebc
run_expect_arena_stdin_rc 1 generated/tests/arena_reject_escaped_bvar.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_curried_const.tebc
run_expect_arena_stdin_rc 1 generated/tests/arena_reject_curried_forge.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_higher_order.tebc
run_expect_arena_stdin_rc 1 generated/tests/arena_reject_higher_order_mismatch.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_dep_app.tebc
run_expect_arena_stdin_rc 0 generated/tests/arena_check_has_type.tebc
run_expect_arena_stdin_rc 1 generated/tests/arena_reject_check_has_type.tebc
echo "[OK] ./build/tlean shared-input .tebc ExprArena checker (argc=11, stdin) matched Lean 4 ExprArena.runArenaBytes (18/18)."

ver_out="$(./build/tlean --version)"
if ! echo "$ver_out" | grep -q "TitaniumLEAN (tlean)"; then
  echo "ERROR: './build/tlean --version' unexpected output: $ver_out" >&2
  exit 1
fi
ver_short="$(./build/tlean -v)"
if [ "$ver_short" != "$ver_out" ]; then
  echo "ERROR: './build/tlean -v' mismatch: $ver_short" >&2
  exit 1
fi
help_out="$(./build/tlean --help)"
if ! echo "$help_out" | grep -q "Usage: tlean"; then
  echo "ERROR: './build/tlean --help' unexpected output: $help_out" >&2
  exit 1
fi
run_expect_rc 0 ./build/tlean -h >/dev/null
st_out="$(./build/tlean --self-test)"
if ! echo "$st_out" | grep -q "kernel self-test: OK"; then
  echo "ERROR: './build/tlean --self-test' unexpected output: $st_out" >&2
  exit 1
fi
sc_out="$(./build/tlean --self-check)"
if ! echo "$sc_out" | grep -q "v2 self-check: OK"; then
  echo "ERROR: './build/tlean --self-check' unexpected output: $sc_out" >&2
  exit 1
fi
run_expect_rc 2 ./build/tlean --unknown-flag >/dev/null
run_expect_rc 2 ./build/tlean --check-export >/dev/null
run_expect_rc 2 ./build/tlean --badflag foo >/dev/null
run_expect_rc 2 ./build/tlean foo bar baz >/dev/null
run_expect_rc 2 ./build/tlean a b c d e f g h i >/dev/null
bare_out="$(./build/tlean || true)"
if ! echo "$bare_out" | grep -q "Usage:"; then
  echo "ERROR: bare './build/tlean' did not print Usage: $bare_out" >&2
  exit 1
fi
io_err_out="$(./build/tlean --check-export tests/export/nonexistent.export || true)"
if ! echo "$io_err_out" | grep -q "cannot open file"; then
  echo "ERROR: missing file did not print diagnostic: $io_err_out" >&2
  exit 1
fi
rej_err_out="$(./build/tlean --check-export tests/export/reject_ill_typed_def.export || true)"
if ! echo "$rej_err_out" | grep -q "export kernel check rejected"; then
  echo "ERROR: rejected export did not print diagnostic: $rej_err_out" >&2
  exit 1
fi
echo "[OK] ./build/tlean CLI UX (--version/-v, --help/-h, --self-test, strict usage exit=2, diagnostics)"

run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_sort0.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_impred_prop.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_beta_id.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_zeta_let.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_whnf_dom_beta.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_const_app.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/arena_reject_non_fn_app.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/arena_reject_dom_mismatch.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/arena_reject_unbound_bvar.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/arena_reject_binder_forge.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/arena_reject_escaped_bvar.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_curried_const.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/arena_reject_curried_forge.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_higher_order.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/arena_reject_higher_order_mismatch.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_dep_app.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/arena_check_has_type.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/arena_reject_check_has_type.tebc
run_expect_rc 2 ./build/tlean --check-tebc generated/tests/nonexistent.tebc
echo "[OK] ./build/tlean --check-tebc <file> matched Lean 4 ExprArena (18/18; missing=2)."

run_expect_rc 0 ./build/tlean --check-tkbc generated/tests/valid_level_imax.tkbc
run_expect_rc 0 ./build/tlean --check-tkbc generated/tests/valid_env_ind.tkbc
run_expect_rc 0 ./build/tlean --check-tkbc generated/tests/valid_proof_irrel.tkbc
run_expect_rc 1 ./build/tlean --check-tkbc generated/tests/reject_dup_commit.tkbc
run_expect_rc 1 ./build/tlean --check-tkbc generated/tests/reject_unsound_large_elim.tkbc
run_expect_rc 1 ./build/tlean --check-tkbc generated/tests/reject_stack_underflow.tkbc
run_expect_rc 2 ./build/tlean --check-tkbc generated/tests/nonexistent.tkbc
echo "[OK] ./build/tlean --check-tkbc <file> matched Lean 4 Bytecode (0,0,0,1,1,1; missing=2)."

run_expect_rc 0 ./build/tlean --check-tebc generated/tests/export_prop_id.tebc
run_expect_rc 0 ./build/tlean --check-tebc generated/tests/export_const_app.tebc
run_expect_rc 1 ./build/tlean --check-tebc generated/tests/export_reject_ill_typed_def.tebc
echo "[OK] ./build/tlean --check-tebc export_{prop_id,const_app,reject_ill_typed_def}.tebc (Frontend.Export -> TEBC) exited 0, 0, 1."

run_expect_rc 0 ./build/tlean --check-export tests/export/valid_univ_def.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_const_app.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_prop_id.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_zeta_let.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_lean4_bi_ni.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_dep_pi_app.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_quot.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_large_300.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_k_and_poly_id.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_crlf.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_no_trailing_nl.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_univ_poly.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_delta_alias.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_ind_bool_nat_lit.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_struct_proj.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_multi_binder_beta.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_poly_option_ind.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_proof_irrel_def.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_multi_univ_uv.export
run_expect_rc 0 ./build/tlean --check-export tests/export/valid_rec_iota.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_ill_typed_def.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_unbound_const.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_def_oob.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_overwrite_expr.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_dot_bypass.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_garbage_char.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_num_overflow.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_ill_typed_lam.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_dangling_bvar.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_ec_univ_args.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_bad_tag_pos.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_ver_extra_tok.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_dup_quot.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_k_wrong_type.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_poly_id_wrong_ret.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_open_lam_bv1_def.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_open_dep_pi_ax.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_empty.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_univ_arity_missing.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_non_positive_ind.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_proj_oob.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_proj_prop_to_type.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_nat_lit_undeclared.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_nested_neg_ind.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_bad_beta_def.export
run_expect_rc 1 ./build/tlean --check-export tests/export/reject_rec_bad_ctor.export
run_expect_rc 2 ./build/tlean --check-export tests/export/nonexistent.export >/dev/null
run_expect_rc 2 ./build/tlean --check-export tests/export >/dev/null
run_expect_rc 0 bash -c './build/tlean --check-export - < tests/export/valid_prop_id.export'
run_expect_rc 0 bash -c './build/tlean --check-export - < tests/export/valid_k_and_poly_id.export'
run_expect_rc 0 bash -c './build/tlean --check-export - < tests/export/valid_poly_option_ind.export'
run_expect_rc 1 bash -c './build/tlean --check-export - < tests/export/reject_ill_typed_def.export >/dev/null'
run_expect_rc 1 bash -c './build/tlean --check-export - < tests/export/reject_nested_neg_ind.export >/dev/null'
run_expect_rc 1 bash -c './build/tlean --check-export - < tests/export/reject_empty.export >/dev/null'
echo "[OK] ./build/tlean --check-export <file|-> matched Lean 4 Export checker (20 valid, 26 adversarial negative, stdin, dir=2, missing=2)."

lean -DwarningAsError=true tests/positive/live_export_oracle.lean > generated/tests/lean4_live_export.export
run_expect_rc 0 ./specs/lean/.lake/build/bin/tlean-emit --check-export-spec generated/tests/lean4_live_export.export
run_expect_rc 0 ./build/tlean --check-export generated/tests/lean4_live_export.export
run_expect_rc 0 bash -c './build/tlean --check-export - < generated/tests/lean4_live_export.export'
python3 -c '
src = open("generated/tests/lean4_live_export.export", encoding="utf-8").read().splitlines()
out = []
tampered = False
for ln in src:
  if not tampered and ln.startswith("#DEF "):
    parts = ln.split()
    out.append(f"#DEF {parts[1]} 1 2")
    tampered = True
  else:
    out.append(ln)
assert tampered
open("generated/tests/lean4_live_export_tampered.export", "w", encoding="utf-8").write("\n".join(out) + "\n")
'
run_expect_rc 1 ./specs/lean/.lake/build/bin/tlean-emit --check-export-spec generated/tests/lean4_live_export_tampered.export
run_expect_rc 1 ./build/tlean --check-export generated/tests/lean4_live_export_tampered.export
run_expect_rc 1 bash -c './build/tlean --check-export - < generated/tests/lean4_live_export_tampered.export >/dev/null'
echo "[OK] Triple-oracle live parity (Official Lean 4 vs tlean-emit spec vs build/tlean native) accepted (0) and tampered #DEF rejected (1)."

python3 -c '
lines = ["0.1.0", "#QUOT", "1 #NS 0 m", "2 #NI 1 0", "3 #NI 1 1", "4 #NI 1 2",
         "1 #US 0", "1 #ES 0", "2 #ES 1", "3 #EP #BD 1 1 1", "4 #EP #BD 1 1 3",
         "#AX 2 1", "#AX 3 4", "5 #EC 2", "6 #EC 3"]
cur = 5
eid = 7
for _ in range(35):
    lines.append(f"{eid} #EA 6 {cur}")
    lines.append(f"{eid+1} #EA {eid} {cur}")
    cur = eid + 1
    eid += 2
dag_root = cur
nid = 5
for i in range(5000):
    lines.append(f"{nid} #NI 1 {i + 10}")
    lines.append(f"{eid} #EA 6 {cur}")
    lines.append(f"{eid+1} #EA {eid} {dag_root}")
    cur = eid + 1
    eid += 2
    # Pad extra shared identity apps to exceed 30,000 expr nodes
    lines.append(f"{eid} #EL #BD 1 1 1")
    lines.append(f"{eid+1} #EA 6 {cur}")
    lines.append(f"{eid+2} #EA {eid+1} {cur}")
    lines.append(f"{eid+3} #EA 6 {eid+2}")
    lines.append(f"{eid+4} #EA {eid+3} {dag_root}")
    eid += 5
    lines.append(f"#DEF {nid} 1 {cur}")
    nid += 1
with open("generated/tests/stress_dag_30k.export", "w", encoding="utf-8") as f:
    f.write("\n".join(lines) + "\n")
lines.append(f"{nid} #NI 1 999999")
lines.append(f"#DEF {nid} 1 2")
with open("generated/tests/stress_dag_30k_tampered.export", "w", encoding="utf-8") as f:
    f.write("\n".join(lines) + "\n")
'
run_expect_rc 0 ./build/tlean --check-export generated/tests/stress_dag_30k.export
run_expect_rc 1 bash -c './build/tlean --check-export generated/tests/stress_dag_30k_tampered.export >/dev/null'
echo "[OK] Mathlib-scale DAG stress test (5,000+ consts, 35,000+ exprs, 2^35 shared DAG memoization) passed (0) and tampered #DEF rejected (1)."

if [ -d data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean ] && lean +leanprover/lean4:v4.33.1 --version >/dev/null 2>&1; then
  STDLIB433=$(lean +leanprover/lean4:v4.33.1 --print-libdir)
  LEAN433="${STDLIB433%/lib/lean}/bin/lean"
  LP433="data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean:$STDLIB433"
  TMP_RIE=$(mktemp -d)
  cat << 'EOF' > "$TMP_RIE/export_riemann_slice.lean"
import Batteries.Logic
open Lean

structure St where
  nextN : Nat := 1
  nextU : Nat := 1
  nextE : Nat := 1
  names : Std.HashMap Name Nat := {}
  univs : Std.HashMap Level Nat := (∅ : Std.HashMap Level Nat).insert .zero 0
  exprs : Std.HashMap Expr Nat := {}
  emitted : NameSet := {}
  lines : Array String := #["0.1.0", "#QUOT"]

abbrev M := StateT St IO

partial def emitName (nm : Name) : M Nat := do
  let st ← get
  if let some id := st.names[nm]? then return id
  match nm with
  | .anonymous => return 0
  | .str p s =>
    let pid ← emitName p
    let st' ← get
    let id := st'.nextN
    set { st' with nextN := id + 1, names := st'.names.insert nm id, lines := st'.lines.push s!"{id} #NS {pid} {s}" }
    return id
  | .num p k =>
    let pid ← emitName p
    let st' ← get
    let id := st'.nextN
    set { st' with nextN := id + 1, names := st'.names.insert nm id, lines := st'.lines.push s!"{id} #NI {pid} {k}" }
    return id

partial def emitLevel (l : Level) : M Nat := do
  let st ← get
  if let some id := st.univs[l]? then return id
  match l with
  | .zero => return 0
  | .succ a =>
    let ua ← emitLevel a
    let st' ← get
    let id := st'.nextU
    set { st' with nextU := id + 1, univs := st'.univs.insert l id, lines := st'.lines.push s!"{id} #US {ua}" }
    return id
  | .max a b =>
    let ua ← emitLevel a
    let ub ← emitLevel b
    let st' ← get
    let id := st'.nextU
    set { st' with nextU := id + 1, univs := st'.univs.insert l id, lines := st'.lines.push s!"{id} #UM {ua} {ub}" }
    return id
  | .imax a b =>
    let ua ← emitLevel a
    let ub ← emitLevel b
    let st' ← get
    let id := st'.nextU
    set { st' with nextU := id + 1, univs := st'.univs.insert l id, lines := st'.lines.push s!"{id} #UIM {ua} {ub}" }
    return id
  | .param nm =>
    let nid ← emitName nm
    let st' ← get
    let id := st'.nextU
    set { st' with nextU := id + 1, univs := st'.univs.insert l id, lines := st'.lines.push s!"{id} #UP {nid}" }
    return id
  | .mvar _ => throw <| IO.userError "mvar level"

def biTag : BinderInfo → String
  | .default => "#BD"
  | .implicit => "#BI"
  | .strictImplicit => "#BS"
  | .instImplicit => "#BC"

partial def emitExpr (e : Expr) : M Nat := do
  match e with
  | .mdata _ inner => emitExpr inner
  | _ =>
    let st ← get
    if let some id := st.exprs[e]? then return id
    match e with
    | .bvar i =>
      let id := st.nextE
      set { st with nextE := id + 1, exprs := st.exprs.insert e id, lines := st.lines.push s!"{id} #EV {i}" }
      return id
    | .sort l =>
      let u ← emitLevel l
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := st'.exprs.insert e id, lines := st'.lines.push s!"{id} #ES {u}" }
      return id
    | .const nm ls =>
      let nid ← emitName nm
      let uIds ← ls.mapM emitLevel
      let st' ← get
      let id := st'.nextE
      let suf := if uIds.isEmpty then "" else " " ++ String.intercalate " " (uIds.map toString)
      set { st' with nextE := id + 1, exprs := st'.exprs.insert e id, lines := st'.lines.push s!"{id} #EC {nid}{suf}" }
      return id
    | .app f a =>
      let fid ← emitExpr f
      let aid ← emitExpr a
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := st'.exprs.insert e id, lines := st'.lines.push s!"{id} #EA {fid} {aid}" }
      return id
    | .lam nm d b bi =>
      let nid ← emitName nm
      let did ← emitExpr d
      let bid ← emitExpr b
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := st'.exprs.insert e id, lines := st'.lines.push s!"{id} #EL {biTag bi} {nid} {did} {bid}" }
      return id
    | .forallE nm d b bi =>
      let nid ← emitName nm
      let did ← emitExpr d
      let bid ← emitExpr b
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := st'.exprs.insert e id, lines := st'.lines.push s!"{id} #EP {biTag bi} {nid} {did} {bid}" }
      return id
    | .letE nm t v b _ =>
      let nid ← emitName nm
      let tid ← emitExpr t
      let vid ← emitExpr v
      let bid ← emitExpr b
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := st'.exprs.insert e id, lines := st'.lines.push s!"{id} #EZ {nid} {tid} {vid} {bid}" }
      return id
    | .proj s idx se =>
      let snid ← emitName s
      let seid ← emitExpr se
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := st'.exprs.insert e id, lines := st'.lines.push s!"{id} #EJ {snid} {idx} {seid}" }
      return id
    | .lit (.natVal n) =>
      let st' ← get
      let id := st'.nextE
      set { st' with nextE := id + 1, exprs := st'.exprs.insert e id, lines := st'.lines.push s!"{id} #EN {n}" }
      return id
    | .lit (.strVal _) => throw <| IO.userError "strVal"
    | .mdata _ inner => emitExpr inner
    | _ => throw <| IO.userError "unsupported expr"

partial def emitDecl (env : Environment) (nm : Name) : M Unit := do
  let st ← get
  if st.emitted.contains nm then return
  let some ci := env.find? nm | return
  match ci with
  | .ctorInfo cti => emitDecl env cti.induct
  | .inductInfo ii =>
    let mut deps := ii.type.getUsedConstants
    for c in ii.ctors do
      if let some (.ctorInfo cti) := env.find? c then
        deps := deps ++ cti.type.getUsedConstants
    for d in deps do
      if d != nm && !ii.ctors.contains d then emitDecl env d
    let st1 ← get
    if st1.emitted.contains nm then return
    let nid ← emitName nm
    let tid ← emitExpr ii.type
    let ups ← ii.levelParams.mapM emitName
    let mut cToks : List String := []
    for c in ii.ctors do
      if let some (.ctorInfo cti) := env.find? c then
        let cnid ← emitName c
        let ctid ← emitExpr cti.type
        cToks := cToks ++ [toString cnid, toString ctid]
    let cSuf := if cToks.isEmpty then "" else " " ++ String.intercalate " " cToks
    let uSuf := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
    modify fun s =>
      let em := ii.ctors.foldl (·.insert ·) (s.emitted.insert nm)
      { s with emitted := em, lines := s.lines.push s!"#IND {ii.numParams} {nid} {tid} {ii.ctors.length}{cSuf}{uSuf}" }
  | .recInfo ri =>
    let mut deps := ri.type.getUsedConstants
    for r in ri.rules do deps := deps ++ r.rhs.getUsedConstants
    for d in deps do
      if d != nm then emitDecl env d
    let st1 ← get
    if st1.emitted.contains nm then return
    let nid ← emitName nm
    let tid ← emitExpr ri.type
    let ups ← ri.levelParams.mapM emitName
    let mut rToks : List String := []
    for r in ri.rules do
      let cnid ← emitName r.ctor
      let rhsid ← emitExpr r.rhs
      rToks := rToks ++ [toString cnid, toString r.nfields, toString rhsid]
    let rSuf := if rToks.isEmpty then "" else " " ++ String.intercalate " " rToks
    let uSuf := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
    modify fun s => { s with emitted := s.emitted.insert nm, lines := s.lines.push s!"#REC {nid} {tid} {ri.numParams} {ri.numIndices} {ri.numMotives} {ri.numMinors} {ri.rules.length}{rSuf}{uSuf}" }
  | .axiomInfo ai =>
    for d in ai.type.getUsedConstants do
      if d != nm then emitDecl env d
    let st1 ← get
    if st1.emitted.contains nm then return
    let nid ← emitName nm
    let tid ← emitExpr ai.type
    let ups ← ai.levelParams.mapM emitName
    let uSuf := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
    modify fun s => { s with emitted := s.emitted.insert nm, lines := s.lines.push s!"#AX {nid} {tid}{uSuf}" }
  | .defnInfo di =>
    for d in di.type.getUsedConstants ++ di.value.getUsedConstants do
      if d != nm then emitDecl env d
    let st1 ← get
    if st1.emitted.contains nm then return
    let nid ← emitName nm
    let tid ← emitExpr di.type
    let vid ← emitExpr di.value
    let ups ← di.levelParams.mapM emitName
    let uSuf := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
    modify fun s => { s with emitted := s.emitted.insert nm, lines := s.lines.push s!"#DEF {nid} {tid} {vid}{uSuf}" }
  | .thmInfo ti =>
    for d in ti.type.getUsedConstants ++ ti.value.getUsedConstants do
      if d != nm then emitDecl env d
    let st1 ← get
    if st1.emitted.contains nm then return
    let nid ← emitName nm
    let tid ← emitExpr ti.type
    let vid ← emitExpr ti.value
    let ups ← ti.levelParams.mapM emitName
    let uSuf := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
    modify fun s => { s with emitted := s.emitted.insert nm, lines := s.lines.push s!"#DEF {nid} {tid} {vid}{uSuf}" }
  | .opaqueInfo oi =>
    for d in oi.type.getUsedConstants do
      if d != nm then emitDecl env d
    let st1 ← get
    if st1.emitted.contains nm then return
    let nid ← emitName nm
    let tid ← emitExpr oi.type
    let ups ← oi.levelParams.mapM emitName
    let uSuf := if ups.isEmpty then "" else " " ++ String.intercalate " " (ups.map toString)
    modify fun s => { s with emitted := s.emitted.insert nm, lines := s.lines.push s!"#AX {nid} {tid}{uSuf}" }
  | .quotInfo _ =>
    modify fun s => { s with emitted := s.emitted.insert nm }

#eval show MetaM Unit from do
  let env ← getEnv
  let targets : List Name := [`And, `Or, `Iff, `Exists, `True, `False, `and_comm, `or_comm, `not_and_iff_or_not_not, `exists_and_left]
  let (_, st) ← (targets.forM (emitDecl env)).run {}
  for ln in st.lines do
    IO.println ln
EOF
  LEAN_PATH="$LP433" "$LEAN433" "$TMP_RIE/export_riemann_slice.lean" > generated/tests/riemann_env_live.export
  rm -rf "$TMP_RIE"
  run_expect_rc 0 ./build/tlean --check-export generated/tests/riemann_env_live.export
  python3 -c '
src = open("generated/tests/riemann_env_live.export", encoding="utf-8").read().splitlines()
out = []
tampered = False
for ln in src:
  if not tampered and ln.startswith("#DEF "):
    parts = ln.split()
    out.append(f"#DEF {parts[1]} 1 2")
    tampered = True
  else:
    out.append(ln)
assert tampered
open("generated/tests/riemann_env_live_tampered.export", "w", encoding="utf-8").write("\n".join(out) + "\n")
'
  run_expect_rc 1 bash -c './build/tlean --check-export generated/tests/riemann_env_live_tampered.export >/dev/null'
  echo "[OK] Live data/riemann_proof (Batteries.Logic, Lean 4.33.1) .export slice accepted (0) and tampered #DEF rejected (1)."
fi

for pos in tests/positive/*.lean; do
  lean -DwarningAsError=true "$pos"
  echo "[OK] Official Lean 4 accepted $pos"
done

for neg in tests/negative/*.lean; do
  if lean "$neg" >/dev/null 2>&1; then
    echo "ERROR: Official Lean 4 unexpectedly accepted negative test $neg!" >&2
    exit 1
  fi
  echo "[OK] Official Lean 4 rejected $neg"
done

echo "=== Gate 7b: Native ./build/tlean drop-in Lean 4 CLI & .lean differential tests ==="
run_expect_rc 0 ./build/tlean tests/positive/round_tuple.lean
run_expect_rc 0 ./build/tlean tests/positive/scope_depth.lean
run_expect_rc 0 ./build/tlean tests/positive/scope_fields.lean
run_expect_rc 1 ./build/tlean tests/negative/scope_capture.lean
run_expect_rc 1 ./build/tlean tests/negative/scope_swap.lean
run_expect_rc 0 ./build/tlean tests/positive/ab_use.lean
run_expect_rc 0 ./build/tlean tests/positive/ab_vs.lean
run_expect_rc 1 ./build/tlean tests/negative/ab_wrong_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/ab_wrong_index_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/nl_end.lean
run_expect_rc 0 ./build/tlean tests/positive/nl_begin.lean
run_expect_rc 0 ./build/tlean tests/positive/nl_steps.lean
run_expect_rc 0 ./build/tlean tests/positive/nl_round.lean
run_expect_rc 1 ./build/tlean tests/negative/nl_bad_eq_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/nl_bad_le_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/nl_bad_target_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/nl_miss_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/nl_unknown_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/ln_t15.lean
run_expect_rc 0 ./build/tlean tests/positive/ln_t25.lean
run_expect_rc 1 ./build/tlean tests/negative/ln_n25_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/dp_shift.lean
run_expect_rc 1 ./build/tlean tests/negative/ln_deep_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/ln_l30.lean
run_expect_rc 0 ./build/tlean tests/positive/ds_outer.lean
run_expect_rc 0 ./build/tlean tests/positive/ds_first.lean
run_expect_rc 0 ./build/tlean tests/positive/ds_final.lean
run_expect_rc 1 ./build/tlean tests/negative/ds_wrong_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/ds_early_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/ds_late_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/ds_coherent.lean
run_expect_rc 1 ./build/tlean tests/negative/ds_cross_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/ln_l70.lean
run_expect_rc 0 ./build/tlean tests/positive/ln_h30.lean
run_expect_rc 0 ./build/tlean tests/positive/ln_h65.lean
run_expect_rc 1 ./build/tlean tests/negative/ln_inv70_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/ln_h65_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/ab_nested.lean
run_expect_rc 0 ./build/tlean tests/positive/ab_two.lean
run_expect_rc 1 ./build/tlean tests/negative/ab_two_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/ab_miss_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/fd_first.lean
run_expect_rc 0 ./build/tlean tests/positive/fd_last.lean
run_expect_rc 1 ./build/tlean tests/negative/fd_unsolved_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/fd_wrong_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/pa_rw.lean
run_expect_rc 0 ./build/tlean tests/positive/pa_have.lean
run_expect_rc 0 ./build/tlean tests/positive/pa_pair.lean
run_expect_rc 1 ./build/tlean tests/negative/pa_rw_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/pa_have_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/pa_pair_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/dp_f15.lean
run_expect_rc 1 ./build/tlean tests/negative/dp_f15_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/dp_f20.lean
run_expect_rc 1 ./build/tlean tests/negative/dp_f20_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/fc_rw.lean
run_expect_rc 0 ./build/tlean tests/positive/fc_rev.lean
run_expect_rc 1 ./build/tlean tests/negative/fc_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/fc_first_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/bn_lemma.lean
run_expect_rc 0 ./build/tlean tests/positive/bn_names.lean
run_expect_rc 1 ./build/tlean tests/negative/bn_collision_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/bn_shadow.lean
run_expect_rc 0 ./build/tlean tests/positive/bt_same.lean
run_expect_rc 1 ./build/tlean tests/negative/bt_same_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/bt_other.lean
run_expect_rc 1 ./build/tlean tests/negative/bt_other_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_later.lean
run_expect_rc 1 ./build/tlean tests/negative/sec_later_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_prefix.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_shadow.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_independent.lean
run_expect_rc 1 ./build/tlean tests/negative/sec_unused_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/sec_paren_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/sec_leak_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_dotted.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_step.lean
run_expect_rc 1 ./build/tlean tests/negative/sec_value_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/sec_no_group_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/sec_name_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_tail.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_other.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_consecutive.lean
run_expect_rc 0 ./build/tlean tests/positive/sec_lift.lean
run_expect_rc 1 ./build/tlean tests/negative/sec_unselected_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/first_alternatives.lean
run_expect_rc 1 ./build/tlean tests/negative/first_exhausted.lean
run_expect_rc 1 ./build/tlean tests/negative/first_incomplete.lean
run_expect_rc 1 ./build/tlean tests/negative/first_dangling.lean
run_expect_rc 1 ./build/tlean tests/negative/first_unknown.lean
run_expect_rc 1 ./build/tlean tests/negative/first_rewrite.lean
run_expect_rc 0 ./build/tlean tests/positive/parent_field.lean
run_expect_rc 1 ./build/tlean tests/negative/parent_nat.lean
run_expect_rc 1 ./build/tlean tests/negative/parent_reversed.lean
run_expect_rc 1 ./build/tlean tests/negative/parent_duplicate.lean
run_expect_rc 0 ./build/tlean tests/positive/refine_scoped.lean
run_expect_rc 1 ./build/tlean tests/negative/refine_sibling.lean
run_expect_rc 1 ./build/tlean tests/negative/have_inferred.lean
run_expect_rc 0 ./build/tlean tests/positive/have_instance.lean
run_expect_rc 0 ./build/tlean tests/positive/negation_scope.lean
run_expect_rc 1 ./build/tlean tests/negative/negation_scope.lean
run_expect_rc 1 ./build/tlean tests/negative/have_instance_type.lean
run_expect_rc 1 ./build/tlean tests/negative/have_instance_scope.lean
run_expect_rc 0 ./build/tlean tests/positive/add_one_symbolic.lean
run_expect_rc 1 ./build/tlean tests/negative/add_one_symbolic.lean
run_expect_rc 1 ./build/tlean tests/negative/round_tuple_nonproduct.lean
run_expect_rc 1 ./build/tlean tests/negative/round_tuple_tail.lean
run_expect_rc 1 bash -c 'printf "def t : Nat × Nat := (1,2⟩\n" | ./build/tlean --stdin'
run_expect_rc 1 bash -c 'printf "def t := (1,)\n" | ./build/tlean --stdin'
long_input=generated/tests/LongInput.lean
printf '%65536sdef afterLimit : Nat := 1\n' '' > "$long_input"
run_expect_rc 0 lean -DwarningAsError=true "$long_input"
run_expect_rc 0 ./build/tlean "$long_input"
run_expect_rc 0 bash -c 'printf "import LongInput\n#check afterLimit\n" | ./build/tlean -I generated/tests --stdin'
printf 'theorem invalidTail : False := True.intro\n' >> "$long_input"
run_expect_rc 0 bash -c 'printf "import LongInput\n" | ./build/tlean -I generated/tests --stdin | grep -Fx generated/tests/LongInput.lean'
run_expect_rc 1 lean -DwarningAsError=true "$long_input"
run_expect_rc 1 ./build/tlean "$long_input"
run_expect_rc 1 bash -c './build/tlean --stdin < generated/tests/LongInput.lean'
run_expect_rc 1 bash -c 'printf "import LongInput\n" | ./build/tlean -I generated/tests --stdin'
printf '%1048576s' '' > "$long_input"
run_expect_rc 0 ./build/tlean "$long_input"
printf ' ' >> "$long_input"
run_expect_rc 1 ./build/tlean "$long_input"
run_expect_rc 1 bash -c 'printf "import LongInput\n" | ./build/tlean -I generated/tests --stdin'
run_expect_rc 0 bash -c '[ "$(./build/tlean -V)" = "0.2.1" ]'
run_expect_rc 0 bash -c '[ "$(./build/tlean --short-version)" = "0.2.1" ]'
run_expect_rc 0 bash -c './build/tlean --features | grep -q "tlean-0.2.1"'
run_expect_rc 0 bash -c './build/tlean --features | grep -q "v2-self-check"'
run_expect_rc 0 bash -c 'grep -q "^version = \"$(./build/tlean --short-version)\"$" specs/lean/lakefile.toml'
run_expect_rc 0 bash -c './build/tlean --features | grep -q "stage2-self-hosted"'
run_expect_rc 0 ./build/tlean tests/positive/kernel_typecheck.lean
run_expect_rc 0 ./build/tlean tests/positive/inductive_and_prop_irrel.lean
run_expect_rc 0 ./build/tlean tests/positive/level_and_env.lean
run_expect_rc 0 ./build/tlean tests/positive/surface_parity.lean
for fixture in tests/positive/delta_alias.lean tests/positive/namespace_scope.lean tests/positive/nat_remainder.lean; do
  run_expect_rc 0 lean -DwarningAsError=true "$fixture"
  run_expect_rc 0 ./build/tlean "$fixture"
done
for fixture in tests/negative/delta_swapped.lean tests/negative/namespace_duplicate.lean tests/negative/namespace_leak.lean tests/negative/nat_remainder_grouping.lean; do
  run_expect_rc 1 lean -DwarningAsError=true "$fixture"
  run_expect_rc 1 ./build/tlean "$fixture"
done
run_expect_rc 0 ./build/tlean tests/positive/unicode_and_syntax.lean
run_expect_rc 0 ./build/tlean tests/positive/implicits_and_typeclasses.lean
run_expect_rc 0 ./build/tlean tests/positive/tactics_suite.lean
run_expect_rc 0 ./build/tlean tests/positive/mathlib_tactics_suite.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/mathlib_tactics_suite.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/mathlib_polymorphic_riemann.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/mathlib_polymorphic_riemann.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/riemann_statements_elab.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/riemann_statements_elab.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/nat_swap.lean
run_expect_rc 1 ./build/tlean tests/negative/nat_swap.lean
run_expect_rc 0 ./build/tlean tests/positive/have_boundary.lean
run_expect_rc 1 ./build/tlean tests/negative/have_boundary.lean
run_expect_rc 0 ./build/tlean tests/positive/relative_open.lean
run_expect_rc 1 ./build/tlean tests/negative/relative_open.lean
run_expect_rc 1 ./build/tlean tests/negative/rewrite_at_missing.lean
run_expect_rc 0 ./build/tlean tests/positive/open_namespace_parity.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/open_namespace_parity.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/pow_and_anon_ctor.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/pow_and_anon_ctor.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/struct_anon_and_named_inst.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/struct_anon_and_named_inst.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/binder_diamond_inst.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/binder_diamond_inst.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/and_forall_and_infer.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/and_forall_and_infer.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/paren_proj_and_arg0.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/paren_proj_and_arg0.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/mvar_lctx_depth.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/mvar_lctx_depth.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/prelude_proj_and_sum.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/prelude_proj_and_sum.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/deep_let_inst.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/deep_let_inst.lean >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/proof_irrel_fast_infer.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/proof_irrel_fast_infer.lean >/dev/null'
run_expect_rc 1 ./build/tlean tests/negative/bad_coefun_missing.lean
run_expect_rc 0 env LEAN_PATH="$(lean --print-libdir)" ./build/tlean tests/positive/induction_nat.lean
for fixture in tests/negative/induction_*_bad.lean; do
  run_expect_rc 1 env LEAN_PATH="$(lean --print-libdir)" ./build/tlean "$fixture"
done
run_expect_rc 0 bash -c 'printf "import Init.Coe\nstructure Box where\n  val : Nat\ndef g1 : Box → Type := fun _ => Nat → Nat\ninstance binst : @CoeFun.{1, 1} Box g1 := ⟨fun b n => b.val + n⟩\ndef use_b (b : Box) (n : Nat) : Nat := b n\n" | LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null'
run_expect_rc 1 bash -c 'printf "import Init.Coe\nstructure Box where\n  val : Nat\ndef use_bad (b : Box) (n : Nat) : Nat := b n\n" | LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null'
run_expect_rc 0 bash -c 'printf "axiom Nat.pow : Nat → Nat → Nat\ndef p1 (a b : Nat) : Nat := a ^ b\ndef p2 (a b c : Nat) : Nat := a ^ b ^ c\ndef p3 (a b c : Nat) : Nat := a * b ^ c\n" | ./build/tlean --stdin >/dev/null'
run_expect_rc 0 bash -c 'printf "def ArithmeticFunction.vonMangoldt : Nat → Nat := fun (n : Nat) => n\nopen ArithmeticFunction in\ndef ok1 (n : Nat) : Nat := Λ n\n" | ./build/tlean --stdin >/dev/null'
run_expect_rc 1 bash -c 'printf "def ArithmeticFunction.vonMangoldt : Nat → Nat := fun (n : Nat) => n\nopen ArithmeticFunction in\ndef ok1 (n : Nat) : Nat := Λ n\ndef bad2 (n : Nat) : Nat := Λ n\n" | ./build/tlean --stdin >/dev/null'
run_expect_rc 0 bash -c 'printf "axiom Complex : Type\naxiom Real : Type\naxiom Int : Type\naxiom Rat : Type\naxiom z0 : ℂ\naxiom r0 : ℝ\naxiom i0 : ℤ\naxiom q0 : ℚ\nrun_cmd pure ()\nattribute [simp] z0\ndef ok : Nat := 0\n" | ./build/tlean --stdin >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/riemann_proof_kernel_check.lean
run_expect_rc 0 bash -c 'lean -DwarningAsError=true tests/positive/riemann_proof_kernel_check.lean >/dev/null'
run_expect_rc 0 bash -c 'printf "theorem t1 (p : Prop) (h : ¬p → False) : p := by by_contra hp; exact h hp\ntheorem t2 (p : Prop) (h : p) : ¬¬p := by push_neg; exact h\ntheorem t3 (p : Prop) (h : ¬¬p) : p := by push_neg at h; exact h\ntheorem t4 : 2 + 2 = 4 := by norm_num\ntheorem t5 (a b : Nat) : a + b = b + a := by ring\ntheorem t6 (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by linarith\n" | ./build/tlean --stdin >/dev/null'
run_expect_rc 0 ./build/tlean tests/positive/riemann_syntax_parity.lean
run_expect_rc 0 bash -c 'printf "instance : Neg Nat := @Neg.mk Nat (fun (n : Nat) => n)\ndef negZero : Nat := -0\n" | ./build/tlean --stdin'
run_expect_rc 0 ./build/tlean -q -DwarningAsError=true tests/positive/kernel_typecheck.lean
run_expect_rc 0 bash -c './build/tlean --stdin < tests/positive/level_and_env.lean'
run_expect_rc 0 ./build/tlean tests/positive/level_cell.lean
run_expect_rc 1 ./build/tlean tests/negative/level_cell_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/cycle_mark.lean
run_expect_rc 1 ./build/tlean tests/negative/cycle_mark_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/cycle_step.lean
run_expect_rc 1 ./build/tlean tests/negative/cycle_step_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/cycle_type_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/right_pair.lean
run_expect_rc 1 ./build/tlean tests/negative/right_pair_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/right_rule.lean
run_expect_rc 1 ./build/tlean tests/negative/right_rule_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/right_witness.lean
run_expect_rc 1 ./build/tlean tests/negative/right_witness_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/right_nonpair_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/level_spines.lean
run_expect_rc 1 ./build/tlean tests/negative/level_spines_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/level_spines_locked_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/level_spines_same_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/level_spines_first.lean
run_expect_rc 0 ./build/tlean tests/positive/motive_result.lean
run_expect_rc 0 ./build/tlean tests/positive/motive_result_prop.lean
run_expect_rc 1 ./build/tlean tests/negative/motive_result_locked_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/motive_result_domain_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/motive_result_type_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/memo_scope.lean
run_expect_rc 1 ./build/tlean tests/negative/memo_scope_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/memo_context_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/compare_spine.lean
run_expect_rc 1 ./build/tlean tests/negative/compare_spine_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/compare_binder.lean
run_expect_rc 1 ./build/tlean tests/negative/compare_binder_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/compare_hole.lean
run_expect_rc 1 ./build/tlean tests/negative/compare_hole_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/compare_sort.lean
run_expect_rc 1 ./build/tlean tests/negative/compare_sort_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/compare_scope.lean
run_expect_rc 1 ./build/tlean tests/negative/compare_scope_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/calc_chain.lean
run_expect_rc 1 ./build/tlean tests/negative/calc_middle_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/calc_source_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/calc_target_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/calc_single.lean
run_expect_rc 1 ./build/tlean tests/negative/calc_single_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/prec_chain.lean
run_expect_rc 1 ./build/tlean tests/negative/prec_chain_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/prec_eq.lean
run_expect_rc 1 ./build/tlean tests/negative/prec_eq_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/prec_sum.lean
run_expect_rc 1 ./build/tlean tests/negative/prec_sum_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/ann_prod.lean
run_expect_rc 1 ./build/tlean tests/negative/ann_prod_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/let_inline.lean
run_expect_rc 0 ./build/tlean tests/positive/let_layout.lean
run_expect_rc 1 ./build/tlean tests/negative/let_layout_bad.lean
run_expect_rc 0 ./build/tlean tests/positive/let_deep.lean
run_expect_rc 1 ./build/tlean tests/negative/let_deep_bad.lean
run_expect_rc 1 ./build/tlean tests/negative/let_escape_bad.lean
run_expect_rc 1 bash -c './build/tlean tests/negative/ill_typed_app.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_prop_large_elim.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_positivity_and_elim.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_universe_and_dup.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_tactic_and_if.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_unicode_syntax.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_missing_instance.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_unify_mismatch.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_expanded_tactics.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_mathlib_tactics.lean >/dev/null'
run_expect_rc 1 bash -c 'lean tests/negative/bad_mathlib_tactics.lean >/dev/null 2>&1'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_polymorphic_ops.lean >/dev/null'
run_expect_rc 1 bash -c 'lean tests/negative/bad_polymorphic_ops.lean >/dev/null 2>&1'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_riemann_statements_elab.lean >/dev/null'
run_expect_rc 1 bash -c 'lean tests/negative/bad_riemann_statements_elab.lean >/dev/null 2>&1'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_open_in_scope.lean >/dev/null'
run_expect_rc 1 bash -c 'lean tests/negative/bad_open_in_scope.lean >/dev/null 2>&1'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_anon_ctor.lean >/dev/null'
run_expect_rc 1 bash -c 'lean tests/negative/bad_anon_ctor.lean >/dev/null 2>&1'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_riemann_proof.lean >/dev/null'
run_expect_rc 1 bash -c 'lean tests/negative/bad_riemann_proof.lean >/dev/null 2>&1'
run_expect_rc 1 bash -c 'printf "theorem bad_rw (a b : Nat) (h : a = b) (p : Nat → Prop) (hp : p b) : p a := by rw [h] at hp; exact hp\n" | ./build/tlean --stdin >/dev/null 2>&1'
run_expect_rc 1 bash -c 'printf "theorem bad_show (a b : Nat) : a = a := by show a = b; rfl\n" | ./build/tlean --stdin >/dev/null 2>&1'
run_expect_rc 1 bash -c 'printf "theorem bad_omega : 2 + 2 = 5 := by omega\n" | ./build/tlean --stdin >/dev/null 2>&1'
run_expect_rc 1 bash -c 'printf "theorem bad_ring (a b : Nat) : a + b = a := by ring\n" | ./build/tlean --stdin >/dev/null 2>&1'
run_expect_rc 1 bash -c 'printf "theorem bad_nn : 2 + 2 = 5 := by norm_num\n" | ./build/tlean --stdin >/dev/null 2>&1'
run_expect_rc 1 bash -c 'printf "theorem bad_lin (a b : Nat) : a ≤ b := by linarith\n" | ./build/tlean --stdin >/dev/null 2>&1'
run_expect_rc 1 bash -c 'printf "theorem bad_bc (a : Nat) : a = a := by by_contra h; exact h\n" | ./build/tlean --stdin >/dev/null 2>&1'
run_expect_rc 1 bash -c './build/tlean tests/negative/bad_riemann_syntax.lean >/dev/null'
run_expect_rc 1 bash -c 'printf "theorem badFa : ∀ : Nat, True := True.intro\n" | ./build/tlean --stdin >/dev/null'
if [ -f data/riemann_proof/src/Statements.lean ]; then
  run_expect_rc 1 bash -c './build/tlean data/riemann_proof/src/Statements.lean >/dev/null'
fi
run_expect_rc 0 ./build/tlean tests/imports/import_main.lean
run_expect_rc 0 ./build/tlean -I tests/imports tests/imports/import_main.lean
run_expect_rc 1 bash -c './build/tlean tests/imports/import_missing.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean tests/imports/import_cycle_a.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean --check-olean specs/lean/.lake/build/lib/lean/Titanium/Kernel/Level.olean | grep -q "\[tlean\] olean check: OK"'
run_expect_rc 0 bash -c './build/tlean --inspect-olean specs/lean/.lake/build/lib/lean/Titanium/Kernel/Level.olean | grep -q "ver=4 .*consts=125 ax=0 def=104 thm=14 ind=1 ctor=5 rec=1"'
run_expect_rc 0 bash -c './build/tlean --verify-olean-kernel specs/lean/.lake/build/lib/lean/Titanium/Kernel/Level.olean | grep -q "\[tlean\] olean kernel verify: OK"'
run_expect_rc 1 bash -c './build/tlean --check-olean tests/positive/kernel_typecheck.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean --inspect-olean tests/positive/kernel_typecheck.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean --verify-olean-kernel tests/positive/kernel_typecheck.lean >/dev/null'
run_expect_rc 2 bash -c './build/tlean --check-olean tests/positive/nonexistent.olean >/dev/null'
run_expect_rc 2 bash -c './build/tlean --inspect-olean tests/positive/nonexistent.olean >/dev/null'
run_expect_rc 2 bash -c './build/tlean --verify-olean-kernel tests/positive/nonexistent.olean >/dev/null'
TMP_OL=$(mktemp -d)
printf 'import Titanium.Kernel.Level\n#check Titanium.Kernel.Level\ndef okOlean : Nat := 42\ndef useLevel (l : Titanium.Kernel.Level) : Titanium.Kernel.Level := l\n' > "$TMP_OL/use_olean.lean"
run_expect_rc 0 ./build/tlean -I specs/lean/.lake/build/lib/lean "$TMP_OL/use_olean.lean"
printf 'import Titanium.Kernel.Level\ndef badLevel (l : Titanium.Kernel.Level) : Nat := l\n' > "$TMP_OL/bad_olean_type.lean"
run_expect_rc 1 bash -c "./build/tlean -I specs/lean/.lake/build/lib/lean \"$TMP_OL/bad_olean_type.lean\" >/dev/null"
cp specs/lean/.lake/build/lib/lean/Titanium/Kernel/Level.olean "$TMP_OL/bad.olean"
python3 -c "import sys; b=bytearray(open(sys.argv[1],'rb').read()); b[0]=66; open(sys.argv[1],'wb').write(b)" "$TMP_OL/bad.olean"
run_expect_rc 1 bash -c "./build/tlean --check-olean \"$TMP_OL/bad.olean\" >/dev/null"
run_expect_rc 1 bash -c "./build/tlean --inspect-olean \"$TMP_OL/bad.olean\" >/dev/null"
run_expect_rc 1 bash -c "./build/tlean --verify-olean-kernel \"$TMP_OL/bad.olean\" >/dev/null"
rm -rf "$TMP_OL"
run_expect_rc 0 bash -c 'printf "%s\n" "theorem equalBytes : \"é\" = \"é\" := rfl" | ./build/tlean --stdin'
run_expect_rc 1 bash -c 'printf "%s\n" "theorem unequalBytes : \"a\" = \"b\" := rfl" | ./build/tlean --stdin'
run_expect_rc 1 bash -c 'printf "%s\n" "theorem prefixBytes : \"ab\" = \"abc\" := rfl" | ./build/tlean --stdin'
run_expect_rc 1 bash -c 'printf "%s\n" "theorem emptyBytes : \"\" = \"a\" := rfl" | ./build/tlean --stdin'
run_expect_rc 0 bash -c 'LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null <<'\''EOF'\''
import Init.Core
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
axiom myIff236 {a : Nat} : a = 0 ↔ a = 1
lemma iff_impl_dot2 (h : 0 = 1) : 0 = 0 := myIff236.2 h
lemma simp_sub_t236 (n : Nat) : (n + 1) - 1 = n := by simp
lemma simp_card_rhs_t236 (n : Nat) : 2 ^ (n + 1 - 1) * (2 - 1) = 2 ^ n := by simp
lemma omega_dvd_t236 (m : Nat) (h : 2 ∣ 2 * m + 1) : False := by omega
lemma rw_at_iff_t236 (P Q : Prop) (h : P ↔ Q) (hp : P) : Q := by
  rw [h] at hp
  exact hp
lemma rw_at_multi_t236 (a b c : Nat) (h : a + b - a = c + 0) : b = c := by
  rw [Nat.add_sub_cancel_left, Nat.add_zero] at h
  exact h
EOF'
run_expect_rc 1 bash -c 'LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null <<'\''EOF'\''
import Init.Core
axiom myIff236 {a : Nat} : a = 0 ↔ a = 1
lemma bad_iff_dot1 (h : 0 = 0) : 1 = 0 := myIff236.1 h
EOF'
run_expect_rc 1 bash -c 'LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null <<'\''EOF'\''
import Init.Data.Nat.Basic
lemma bad_simp_t236 (n : Nat) : (n + 1) - 1 = n + 1 := by simp
EOF'
run_expect_rc 1 bash -c 'LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null <<'\''EOF'\''
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
lemma bad_omega_t236 (m : Nat) (h : 2 ∣ 2 * m) : False := by omega
EOF'
run_expect_rc 1 bash -c 'LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null <<'\''EOF'\''
import Init.Data.Nat.Lemmas
lemma bad_rw_at_t236 (a b : Nat) (h : a + b - a = 3) : b = 4 := by
  rw [Nat.add_sub_cancel_left] at h
  exact h
EOF'
run_expect_rc 0 bash -c 'LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null <<'\''EOF'\''
import Init
namespace NsA.NsB
def f237 (n : Nat) : Nat := n + 1
lemma unfold_ns_t237 (n : Nat) : f237 n = n + 1 := by
  unfold f237
  rfl
end NsA.NsB
lemma refine_beta_t237 (i m0 k m : Nat)
    (hm : (1 + 2 ^ (i + 2) * (2 * m0 + 1)) ^ (2 ^ k) = 1 + 2 ^ (k + (i + 2)) * (2 * m + 1))
    (ax_ring : (1 + 2 ^ (k + (i + 2)) * (2 * m + 1)) ^ 2 =
      1 + 2 ^ (k + 1 + (i + 2)) * (2 * (m + 2 ^ (i + k) * (2 * m + 1) ^ 2) + 1)) :
    ∃ m'\'' : Nat, (1 + 2 ^ (i + 2) * (2 * m0 + 1)) ^ (2 ^ (k + 1)) =
      1 + 2 ^ (k + 1 + (i + 2)) * (2 * m'\'' + 1) := by
  refine ⟨m + 2 ^ (i + k) * (2 * m + 1) ^ 2, ?_⟩
  rw [Nat.pow_succ 2 k, Nat.pow_mul, hm]
  exact ax_ring
lemma rcases_or_rfl_t237 (k : Nat) (h : ∃ m : Nat, k = 2 * m ∨ k = 2 * m + 1)
    (h1 : ∀ m : Nat, 2 * m = 2 * m) (h2 : ∀ m : Nat, 2 * m + 1 = 2 * m + 1) :
    k = k := by
  rcases h with ⟨m, rfl | rfl⟩
  · exact h1 m
  · exact h2 m
lemma rev_rfl_t237 (f : Nat → Nat) (y : Nat) (h : ∃ k : Nat, f k = y) (g : ∀ k : Nat, f k = f k) :
    y = y := by
  obtain ⟨k, rfl⟩ := h
  exact g k
universe u
axiom MyOne237 (G : Type u) : G
axiom MyPow237 (G : Type u) : G → Nat → G
axiom my_pow_mul_237 {G : Type u} (a : G) (m n : Nat) : MyPow237 G a (m * n) = MyPow237 G (MyPow237 G a m) n
axiom my_one_pow_237 {G : Type u} (n : Nat) : MyPow237 G (MyOne237 G) n = MyOne237 G
lemma poly_rw_t237 {G : Type*} {g : G} (hg : MyPow237 G g 2 = MyOne237 G) (m : Nat) :
    MyPow237 G g (2 * m) = MyOne237 G := by
  rw [my_pow_mul_237, hg, my_one_pow_237]
EOF'
run_expect_rc 1 bash -c 'LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null <<'\''EOF'\''
import Init.Core
namespace NsA.NsB
lemma bad_unfold_t237 (n : Nat) : n = n := by
  unfold nonexistent_sym_237
  rfl
end NsA.NsB
EOF'
run_expect_rc 1 bash -c 'LEAN_PATH="$(lean --print-libdir)" ./build/tlean --stdin >/dev/null <<'\''EOF'\''
import Init.Core
lemma bad_rcases_or_rfl_t237 (k : Nat) (h : ∃ m : Nat, k = 2 * m ∨ k = 2 * m + 1) :
    k = 0 := by
  rcases h with ⟨m, rfl | rfl⟩
  · rfl
  · rfl
EOF'
if [ -f data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  run_expect_rc 0 bash -c './build/tlean --check-olean data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean | grep -q "\[tlean\] olean check: OK"'
  run_expect_rc 0 bash -c './build/tlean --inspect-olean data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean | grep -q "ver=2 imports=8315 "'
  run_expect_rc 0 bash -c './build/tlean --check-olean data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean | grep -q "\[tlean\] olean check: OK"'
  run_expect_rc 0 bash -c './build/tlean --inspect-olean data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean | grep -q "ver=2 .*consts=39"'
  run_expect_rc 0 bash -c './build/tlean --verify-olean-kernel data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean | grep -q "\[tlean\] olean kernel verify: OK"'
  for mod in \
    Mathlib/NumberTheory/LSeries/DirichletContinuation.olean \
    Mathlib/NumberTheory/DirichletCharacter/Basic.olean \
    Mathlib/Data/Complex/Basic.olean; do
    p="data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/$mod"
    run_expect_rc 0 bash -c "./build/tlean --inspect-olean \"$p\" | grep -q 'ver=2 '"
    run_expect_rc 0 bash -c "./build/tlean --verify-olean-kernel \"$p\" | grep -q '\[tlean\] olean kernel verify: OK'"
  done
  run_expect_rc 0 bash -c 'printf "import Mathlib.Init\n" | ./build/tlean -I data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean -I data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean --stdin >/dev/null'
  run_expect_rc 0 bash -c 'LEAN_PATH=data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean:data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean ./build/tlean --stdin <<< "import Mathlib.Init" >/dev/null'
  RIEMANN_STD="$(lean +leanprover/lean4:v4.33.1 --print-libdir 2>/dev/null || lean --print-libdir)"
  RIEMANN_LP="data/riemann_proof/src:$(ls -d data/riemann_proof/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':'):$RIEMANN_STD"
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_zpow.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_zpow_zero_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_zpow_one_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_zpow_branch_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_zpow_missing_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_units.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_units_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unfold_kernel.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unfold_kernel_value_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unfold_kernel_name_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_at_goal.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_at_goal_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_at_not.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_at_not_reverse.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_at_not_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/subtype_method.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/subtype_method_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/subtype_receiver.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/subtype_receiver_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unit_span.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unit_span_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rcases_nat.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rcases_nat_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rcases_two.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rcases_two_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rcases_plain.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/project_product.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/project_product_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_lt_at.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_ne_at.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/literal_product.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_ne_at_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_lt_at_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/literal_product_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/modeq_notation.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/modeq_notation_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/modeq_operator.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/modeq_operator_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/zmodeq_notation.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/zmodeq_notation_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_map_neg.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_map_neg_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_unit_pow.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_unit_pow_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_mem_factors.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_mem_factors_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_quotient_early.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_quotient_early_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_binomial.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_binomial_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_implicit.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_implicit_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/iff_mod_dvd.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/iff_mod_dvd_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/iff_dvd_mod.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/iff_dvd_mod_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sum_lower_bound.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sum_lower_bound_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/power_cancel_dvd.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/power_cancel_dvd_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/restore_sum.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/restore_sum_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/restore_obtain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/restore_obtain_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/lift_branch.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/lift_branch_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ctor_iff.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ctor_iff_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ctor_iff_mem.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ctor_iff_mem_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_left_default.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_left_default_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_right_default.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_right_default_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_default_nested.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_default_nested_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_project.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_project_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/plain_simp_neg_unit.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/plain_simp_neg_unit_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/plain_simp_neg_nested.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/plain_simp_neg_nested_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/plain_simp_neg_pair.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/plain_simp_neg_pair_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/field_rank.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/field_rank_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sort_class.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sort_class_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sort_class_locked_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/owner_keep.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/owner_keep_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_chain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_chain_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nar_base.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nar_comm.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nar_semi.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nar_semi_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nar_hom.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nar_hom_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nar_shadow_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/in_muOne.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/in_muElem.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/in_muZero.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/in_muEqu.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/in_muEqu_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/in_muInst.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/in_muOf.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_div.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_div_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_project.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_ring.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_ring_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_comm.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obj_comm_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_alg.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_alg_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_mod.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_mod_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_semi.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_semi_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_apply.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_shadow_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/inherited_apply_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/field_carrier.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/field_carrier_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/field_smul.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/field_smul_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/applied_field.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/applied_field_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/intro_nested.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/intro_nested_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/intro_witness.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/intro_witness_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/intro_witness_eq.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/intro_witness_eq_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/z_witness.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/z_same.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/z_witness_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/z_same_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/distrib_rewrite.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/distrib_rewrite_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/distrib_branch.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/distrib_branch_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/distrib_close.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/distrib_close_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/distrib_name_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/distrib_body_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_factors.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_factors_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pair_right_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_bullets.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_bullets_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mem_split.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mem_split_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rec_eq_tok.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rec_eq_def.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rec_explicit_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rec_self.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rec_self_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rec_family.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rec_family_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ann_sub.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ann_sub_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ann_element.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ann_element_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/tw_alias.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_cancel.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_cancel_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_conjugate.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_conjugate_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_tail.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_tail_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_assoc.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_assoc_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_rw.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_real.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_arrow.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_wrap.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_wrap_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_power.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_fun.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_inv.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_int.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_int_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_paren.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_ann.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_neq.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_member.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_member_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_set.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_set_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_nested.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_nested_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_center.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_shadow_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_unknown_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_scope.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/exists_scope_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/calc_product.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/calc_product_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/calc_lift.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/calc_lift_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/calc_layout_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_sub.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_sub_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_closure.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_closure_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_one.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_finite.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_small.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_small_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_pow.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cd_unit.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_loc.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_loc_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_split.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_split_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_triple.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_triple_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_split_eq.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/grp_split_eq_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/hv_block.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/hv_block_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/hv_clause.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/hv_clause_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/hv_noescape.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/hv_wrong_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ct_fun.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ct_ctr.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ct_simple.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ct_mem.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ct_le.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cc_extra.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cc_type.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cc_via.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cc_mem.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/br_hc.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/bc_hc.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ct_le_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cc_extra_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/bt_cl.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/bt_cl_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/br_def.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ct_pow.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/br_conj.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sc_expand_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sc_unknown_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sc_wrong_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sc_inv_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_sym.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_no.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_27.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_rw.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_pos.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_bound_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_zero_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_v_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ca_sym_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mq_cast.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mq_given.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mq_hom.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mq_pair.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mq_anon.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mq_given_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sg_self.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sg_local.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sg_miss_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sg_wrong_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sg_inv_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sg_label_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sg_dup_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sg_top.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_pow_intro.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_motive.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_pow_intro_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rw_motive_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ofp_var.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ofp_all.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ofp_mul.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ofp_one.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ofp_all_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ofp_mul_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ofp_unrelated_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ofp_one_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/gn_nested.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/gn_repeat.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/gn_nested_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/gn_repeat_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_fin.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_single.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_false_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_empty.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_id.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_two.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_mixed_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_ds.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_ds_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_apply_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_rfl.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cf_last.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pi_triple.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pi_swap_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pi_display.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pi_dom_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/pi_in.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/fd_four.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/fd_short_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/as_chain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/as_order_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/is_closure.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/is_closure_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mx_hom.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mx_interchange.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mx_hom_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/mx_interchange_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/wt_exist.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/wt_bound.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/wt_wrong_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/wt_proof_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/po_pair.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/po_tail.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/po_split.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/po_reverse_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/po_missing_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/po_rhs_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/da_first.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/da_first_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/da_triple.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/da_triple_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/aq_local.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/aq_qual.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/aq_app.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/aq_un.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/aq_ex.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/aq_goal_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/aq_arg_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/aq_qual_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/im_one.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/im_chain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/im_element_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/im_missing_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sw_named.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sw_same.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sw_order_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sw_tail_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sw_plain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sw_no_import_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ml_pair.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ml_sq.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ml_pair_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ml_sq_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ml_missing_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ml_proj.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/am_inv.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/am_direct.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/am_element_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/am_tail_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/fp_pair.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/fp_nested.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/fp_factor_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/fp_field_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/fp_exp_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_rotate.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_rotate_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_flip.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/group_flip_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/complex_conj.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/complex_conj_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/complex_inv.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/complex_inv_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_pow_nonzero.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_pow_nonzero_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_not_dvd.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_not_dvd_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_mul_show.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_mul_show_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_value.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nat_value_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/vec_apply.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/vec_apply_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/vec_local.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/vec_size_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/vec_type_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/vec_empty.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/vec_empty_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_poly.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_poly_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_apply.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_apply_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_choice.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_choice_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_local.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_explicit.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/carrier_shadow_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/projected_order.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/projected_order_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nested_quotient.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/nested_quotient_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/local_comm.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/local_comm_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ctor_iff_repeat.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ctor_iff_repeat_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_set.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_set_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_flip.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_flip_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/single_eq.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/single_eq_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/single_local.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/single_local_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_grow.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_grow_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_permute.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_permute_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_equalities.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/or_equalities_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unfold_chain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unfold_chain_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unfold_both.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/unfold_both_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/trailing_fun.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/trailing_hole.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/trailing_subgroup.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/trailing_fun_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/trailing_hole_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/trailing_subgroup_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ext_group.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ext_group_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ext_monoid.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/ext_monoid_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/commute_bound_mul.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/commute_bound_mul_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/commute_bound_add.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/commute_bound_add_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/commute_bound_right.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/commute_bound_right_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_prefix.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_prefix_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_prefix_nat.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_prefix_nat_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_card.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_card_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/refl_tactic.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/refl_tactic_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/refl_implicit.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/refl_implicit_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/transport.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/transport_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/transport_reverse.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/transport_reverse_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/transport_member.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/transport_member_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_shared.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_shared_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_range.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_range_map_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_free.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_capture_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/factor_nat.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/factor_nat_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/instance_local.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/instance_local_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/lambda_domain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/lambda_domain_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/named_case.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/named_case_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_product.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_product_fst_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_product_snd_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/simp_product_rhs_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_rewrite.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_rewrite_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/power_nonzero.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/power_nonzero_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/power_wrong_rhs.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/order_inference.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/order_inference_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/infer_bijective.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/infer_bijective_image_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/infer_bijective_fields_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/refine_cyclic.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/refine_cyclic_missing.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/refine_cyclic_wrong.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/refine_cyclic_extra.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/disequality_order.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/disequality_order_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/disequality_order_mismatch.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/quotient_order.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/quotient_order_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/opposite_hint_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/enat_cast.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/enat_cast_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/valuation_rewrite.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/push_cast.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/push_cast_missing.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/push_cast_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/projection_chain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/projection_chain_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_rewrite_goal.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_rewrite_bound_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_rewrite_index_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/strict_reduction.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/strict_reduction_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/omega_successor.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/omega_successor_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/omega_difference.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/omega_difference_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/omega_strict_difference.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/omega_strict_difference_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_power_chain.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_power_chain_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_negative_iff.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_order.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cases_expr.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/apply_second_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obtain_bound.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obtain_bound_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/obtain_annotation_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_closure.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_shadow.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_closure_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_shadow_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_value.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_clear_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/set_value_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/order_placeholders.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/order_placeholders_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/power_positive.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/power_positive_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/power_even_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_zero.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/cast_zero_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/modular_unit.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/modular_unit_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/split_cond.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/split_cond_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rwa_at.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rwa_at_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sum_bounds.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/sum_bounds_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/branch_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_at_power.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/rewrite_at_wrong.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/divisibility.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/divisibility_bad.lean
  run_expect_rc 0 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/abs_power.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/abs_power_bad.lean
  run_expect_rc 1 env LEAN_PATH="$RIEMANN_LP" ./build/tlean tests/imports/lt_ne_bad.lean
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Basic\\ntheorem leftStep : Nat.Coprime 5 2 := by norm_num\\ntheorem rightStep : Nat.Coprime 2 3 := by norm_num\\ntheorem powerStep (n : ℕ) : Nat.Coprime 5 (2 ^ n) := Nat.Coprime.pow_right n (by norm_num)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Basic\\ntheorem compositePair : Nat.Coprime 4 6 := by norm_num\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Init\\ntheorem liftBound {s m : ℕ} (h : s ≤ m) : s + 2 ≤ m + 2 := by omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Init\\ntheorem reversedBound {s m : ℕ} (h : s ≤ m) : m + 2 ≤ s + 2 := by omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\ndef testHom (A B : Type) [Monoid A] [Monoid B] : Type := A →* B\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\ndef missingMonoid (A B : Type) : Type := A →* B\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.Coset.Defs\\ndef quotientType (G : Type) [Group G] (H : Subgroup G) : Type := G ⧸ H\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.Coset.Defs\\ndef missingQuotient (A B : Type) (x : B) : Type := A ⧸ x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef needed [CommGroup (Units Int)] : Nat := 1\\ndef derived : Nat := needed\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef needed (A : Type) [Monoid A] [CommGroup (Units A)] : Nat := 1\\ndef missing (A : Type) [Monoid A] : Nat := needed A\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev TripleUnits (n : Nat) : Type := Units (ZMod (2 ^ n)) × Units Int × Units Int\\ndef quotientKernel (n : Nat) (x : TripleUnits n) : Subgroup (TripleUnits n) := (QuotientGroup.mk\\x27 (Subgroup.zpowers x)).ker\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef missingNormal (G : Type) [Group G] (N : Subgroup G) : Subgroup G := (QuotientGroup.mk\\x27 N).ker\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\ndef signZ (n : Nat) : Prop := (-1 : ZMod (2 ^ n)) = 1\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\ndef signBad : Prop := (-1 : Bool) = true\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.Coset.Defs\\ndef namedQ (G : Type) [Group G] (H : Subgroup G) (x : G) : G ⧸ H := QuotientGroup.mk (s := H) x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.Coset.Defs\\ndef namedQ (G : Type) [Group G] (H : Subgroup G) (x : G) : G ⧸ H := QuotientGroup.mk (bad := H) x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.Coset.Defs\\ndef invalidQ (G : Type) [Group G] (x : G) : G := QuotientGroup.mk (s := x) x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nimport Mathlib.GroupTheory.OrderOfElement\\ndef quotientCyclic (n : Nat) (x : Units (ZMod (2 ^ n))) : Prop := IsCyclic (Units (ZMod (2 ^ n)) ⧸ Subgroup.zpowers x)\\ndef quotientOrder (n : Nat) (x : Units (ZMod (2 ^ n))) : Prop := orderOf (QuotientGroup.mk (s := Subgroup.zpowers x) x) = 2\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\ndef intToMod (n : Nat) (a : Int) : ZMod (2 ^ n) := (a : ZMod (2 ^ n))\\ndef orderBounds (n : Nat) : Nat := max 1 (n + 1 - min n 2)\\ntheorem leftSum (n m : Nat) : n + 1 - m = (n + 1) - m := rfl\\ntheorem leftDiff (n m p : Nat) : n - m - p = (n - m) - p := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\ndef badInt (a : Int) : Bool := (a : Bool)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef checkMap (G : Type) [CommGroup G] (H : Subgroup G) : Prop := Function.Bijective (fun x : H => (QuotientGroup.mk (x : G) : G ⧸ H))\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef badMap (G : Type) [CommGroup G] (H : Subgroup G) : Prop := Function.Bijective (fun x : H => (x : Bool))\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef needsComm (A : Type) [CommMonoid A] : Prop := True\\ndef quotientComm (G : Type) [CommGroup G] (H : Subgroup G) : Prop := needsComm (G ⧸ H)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef needsComm (A : Type) [CommMonoid A] : Prop := True\\ndef missingComm (G : Type) [Group G] (H : Subgroup G) [H.Normal] : Prop := needsComm (G ⧸ H)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.Index\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef doubleQuotient (G : Type) [CommGroup G] (H : Subgroup G) : Prop := Nat.card ((G ⧸ H) ⧸ (powMonoidHom 2 : (G ⧸ H) →* _).range) = 2\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.Index\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef badRange (G : Type) [CommGroup G] (H : Subgroup G) : Subgroup G := (powMonoidHom 2 : (G ⧸ H) →* _).range\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'def familyArrow (F : Nat → Type) (n : Nat) : Type := (F n) → F n\\ndef grouped : Type := (m n : Nat) → Nat\\n' | ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'def invalidArrow (F : Nat → Type) (n : Nat) : Type := (F n) → n\\n' | ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ntheorem joinChain (x y z : Nat) : x ⊔ y ⊔ z = (x ⊔ y) ⊔ z := rfl\\ntheorem meetBeforeJoin (x y z : Nat) : x ⊔ y ⊓ z = max x (min y z) := rfl\\ndef generators (G : Type) [Group G] (x y : G) : Prop := Subgroup.closure {x,y,x,y} = ⊤\\ndef pairSet (x y : Nat) : Set Nat := {x,y}\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef mixedSet (x : Nat) : Set Nat := {x,true}\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef equivProduct (G H : Type) [Group G] [Group H] : Prop := Nonempty (G ≃* G × H)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev ProjectionUnits (n : Nat) : Type := Units (ZMod (2 ^ n)) × Units Int × Units Int\\ndef projectionKernel (n : Nat) : Subgroup (ProjectionUnits n) := ((MonoidHom.snd (Units Int) (Units Int)).comp (MonoidHom.snd (Units (ZMod (2 ^ n))) (Units Int × Units Int))).ker\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.Index\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev TripleUnits (n : Nat) : Type := Units (ZMod (2 ^ n)) × Units Int × Units Int\\ndef quotientEquiv (s : Nat) : Prop := Nonempty ((TripleUnits (s + 2) ⧸ Subgroup.zpowers ((-1, 1, 1) : TripleUnits (s + 2))) ≃* Units Int)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.Commutator.Basic\\ndef rangeMixed (g : Fin 4 → Nat) : Set Nat := Set.range g\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.Field.Defs\\ndef fieldOps {L : Type*} [Field L] (x : L) (q : Nat) : Prop := x ^ 2 = -(q : L)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\ndef genField {L : Type*} [Field L] [Algebra ℚ L] (a b : L) : Prop := IntermediateField.adjoin ℚ {a, b} = ⊤\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\ntheorem traceMember (ζ a b : L) : ζ + ζ⁻¹ ∈ joinFields ζ a b := (le_sup_right : traceField ζ ≤ pairField a b ⊔ traceField ζ) (mem_adjoin_simple_self ℚ _)\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen NumberField IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\ntheorem traceMember (ζ a b : L) : ζ + ζ⁻¹ ∈ joinFields ζ a b := (le_sup_right : traceField ζ ≤ pairField a b ⊔ traceField ζ) (mem_adjoin_simple_self ℚ _)\\ndef joinElem (ζ a b : L) : joinFields ζ a b := ⟨ζ + ζ⁻¹, traceMember ζ a b⟩\\nabbrev joinSubfield (ζ a b : L) : Subfield (joinFields ζ a b) := maximalRealSubfield (joinFields ζ a b)\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef selectEntry (n : ℕ) (x : L) (σ : L ≃ₐ[ℚ] L) : ℕ := n\\ndef applyEntry (n : ℕ) (x : L) (σ : L ≃ₐ[ℚ] L) : ℕ := selectEntry n x σ\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef selectEntry (n : ℕ) (x : L) (σ : L ≃ₐ[ℚ] L) : ℕ := n\\ndef applyEntry (n : ℕ) (x : L) (σ : L ≃ₐ[ℚ] L) : ℕ := selectEntry x n σ\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nnoncomputable section\\ndef evalRing : Set (ℕ →+* ℂ) := {φ | φ 1 = Complex.I}\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nnoncomputable section\\ndef evalRing : Set (ℕ →+* ℂ) := {φ | φ True = Complex.I}\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef congruence (n : ℕ) (u : Units (ZMod n)) (l : ℤ) : Prop := (u : ZMod n) = (l : ZMod _)\\ndef forgetTag (n : ℕ) : Multiplicative (ZMod n) := Multiplicative.ofAdd 1\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef congruence (n : ℕ) (u : Units (ZMod n)) (l : ℤ) : Prop := (u : ZMod n) = (l : ZMod _)\\ndef forgetTag (n : ℕ) : Multiplicative (ZMod n) := Multiplicative.ofAdd True\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef congruence (n : ℕ) (u : Units (ZMod n)) (l : ℤ) : Prop := (u : ZMod n) = (l : ZMod (n + 1))\\ndef forgetTag (n : ℕ) : Multiplicative (ZMod n) := Multiplicative.ofAdd 1\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.SpecificGroups.Cyclic\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nnoncomputable section\\nabbrev UnitFactors (e : ℕ) : Type := Units (ZMod (2 ^ (e + 2))) ⧸ Subgroup.zpowers (-1 : Units (ZMod (2 ^ (e + 2))))\\nabbrev Factors (e : ℕ) : Type := (Units ℤ × Units ℤ) × UnitFactors e\\ndef orderInProduct (e : ℕ) (g : Factors e) : ℕ := orderOf g\\ndef cyclicFactor (e : ℕ) : Prop := IsCyclic (UnitFactors e)\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.SpecificGroups.Cyclic\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nnoncomputable section\\nabbrev UnitFactors (e : ℕ) : Type := Units (ZMod (2 ^ (e + 2))) ⧸ Subgroup.zpowers (-1 : Units (ZMod (2 ^ (e + 2))))\\nabbrev Factors (e : ℕ) : Type := (Units ℤ × Units ℤ) × UnitFactors e\\ndef orderInProduct (e : ℕ) (g : Factors e) : Bool := orderOf g\\ndef cyclicFactor (e : ℕ) : Prop := IsCyclic (UnitFactors e)\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nnoncomputable section\\ndef closedUnder {L : Type} [Field L] [Algebra ℚ L] (f : L → L) (a : L) : Prop :=\\n  ∀ x : ℚ⟮a⟯, f x = a\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nnoncomputable section\\ndef closedUnder {L : Type} [Field L] [Algebra ℚ L] (f : Bool → L) (a : L) : Prop :=\\n  ∀ x : ℚ⟮a⟯, f x = a\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\ndef checkSuccessor : PositivityExt where\\n  eval {u α} _zα pα? e :=\\n    match pα? with\\n    | none => throwError \"missing order\"\\n    | some _pα => do\\n      match u, α, e with\\n      | 0, ~q(ℕ), ~q(Nat.succ \$n) =>\\n        assertInstancesCommute\\n        return .positive q(Nat.succ_pos \$n)\\n      | _, _, _ => throwError \"expected successor\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\n@[positivity Nat.succ _]\\ndef checkSuccessor : PositivityExt where\\n  eval {u α} _zα pα? e :=\\n    match pα? with\\n    | none => throwError \"missing order\"\\n    | some _pα => do\\n      match u, α, e with\\n      | 0, ~q(ℕ), ~q(Nat.succ \$n) =>\\n        assertInstancesCommute\\n        return .positive q(Nat.succ_pos \$n)\\n      | _, _, _ => throwError \"expected successor\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\ndef checkSuccessor : PositivityExt where\\n  eval {u α} _zα pα? e :=\\n    match pα? with\\n    | none => throwError \"missing order\"\\n    | some _pα => do\\n      match u, α, e with\\n      | 0, ~q(ℕ), ~q(Nat.succ \$n) =>\\n        assertInstancesCommute\\n        return .positive q(Nat.succ \$n)\\n      | _, _, _ => throwError \"expected successor\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\ndef checkSuccessor : PositivityExt where\\n  eval {u α} _zα pα? e :=\\n    match pα? with\\n    | none => throwError \"missing order\"\\n    | some _pα => do\\n      match u, α, e with\\n      | 0, ~q(ℕ), ~q(Nat.pred \$n) =>\\n        assertInstancesCommute\\n        return .positive q(Nat.succ_pos \$n)\\n      | _, _, _ => throwError \"expected successor\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\ndef checkSuccessor : PositivityExt where\\n  eval {u α} _zα pα? e :=\\n    match pα? with\\n    | none => throwError \"missing order\"\\n    | some _pα => do\\n      match u, α, e with\\n      | 0, ~q(ℕ), ~q(Nat.succ \$n) =>\\n        assertInstancesCommute\\n        return .positive q(Nat.succ_pos \$missing)\\n      | _, _, _ => throwError \"expected successor\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\ndef checkSuccessor : PositivityExt where\\n  eval {u α} _zα pα? e :=\\n    match pα? with\\n    | none => throwError \"missing order\"\\n    | some _pα => do\\n      match u, α, e with\\n      | 0, ~q(ℕ), ~q(Nat.succ \$n) =>\\n        assumeFalseCheck\\n        return .positive q(Nat.succ_pos \$n)\\n      | _, _, _ => throwError \"expected successor\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\n@[positivity Nat.succ _]\\ndef rejectExt : PositivityExt where\\n  eval {_u _α} _zα pα? _e := match pα? with\\n    | none => throwError \"no order\"\\n    | some _pα => throwError \"no match\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\n@[positivity Nat.zero _]\\ndef rejectExt : PositivityExt where\\n  eval {_u _α} _zα pα? _e := match pα? with\\n    | none => throwError \"no order\"\\n    | some _pα => throwError \"no match\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\n@[positivity Nat.succ _]\\ndef rejectExt : PositivityExt where\\n  eval {_u _α} _zα pα? _e := match pα? with\\n    | none => true\\n    | some _pα => throwError \"no match\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\n@[positivity Nat.succ _]\\ndef wrongExtension : Nat := 0\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\ndef successor (n : Nat) : Nat := n.succ\\n@[positivity Mathlib.Meta.Positivity.successor _]\\ndef rejectExt : PositivityExt where\\n  eval {_u _α} _zα pα? _e := match pα? with\\n    | none => throwError \"no order\"\\n    | some _pα => throwError \"no match\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef returned (n : Nat) : Lean.Meta.MetaM Nat := do return n\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef returned (n : Nat) : Lean.Meta.MetaM Nat := do return true\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef rewrap (n : Nat) : Option Nat := do return n\\ntheorem rewrapEq (n : Nat) : rewrap n = some n := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef rewrap (n : Nat) : Option Nat := do return n\\ntheorem rewrapEq (n : Nat) : rewrap n = none := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef failBoth (n : Option Nat) : Lean.Meta.MetaM Nat := do match n with | none => throwError \"no\" | some _a => throwError \"some\"\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef failBoth (n : Option Nat) : Lean.Meta.MetaM Nat := do match n with | none => throwError \"no\" | some a => a\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef unary (a : Q(ℕ)) : Expr := q(Nat.succ \$a)\\ntheorem reflected (a : Q(ℕ)) : unary a = Lean.Expr.app q(Nat.succ) a := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef unary (a : Q(ℕ)) : Expr := q(Nat.succ \$a)\\ntheorem reflected (a : Q(ℕ)) : unary a = Lean.Expr.app q(Nat.pred) a := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef badS (a : Q(Bool)) : Expr := q(Nat.succ \$a)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef rawS (a : Expr) : Expr := q(Nat.succ \$a)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\ndef rejectExt : PositivityExt where\\n  eval {u α} _zα pα? e := match pα? with\\n    | none => throwError \"no order\"\\n    | some _pα => throwError \"no match\"\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nnamespace Mathlib.Meta.Positivity\\nopen Lean Meta Qq\\ndef rejectExt : PositivityExt where\\n  eval {u α} _zα pα? e := e\\nend Mathlib.Meta.Positivity\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Init\\ndef keep {α : Type} [Inhabited α] (x : α) : α := x\\ndef kept : Nat := keep 0\\ntheorem keepVal : kept = 0 := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Init\\ndef keep {α : Type} [Inhabited α] (x : α) : α := x\\ndef kept : Nat := keep 0\\ntheorem keepVal : kept = 1 := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Init.Data.Option.Basic\\ndef dependentChoice (P : Option Nat → Type) (d : P none) (g : (n : Nat) → P (some n))\\n    (x : Option Nat) : P x :=\\n  match x with\\n  | none => d\\n  | some n => g n\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Init.Data.Option.Basic\\ndef dependentChoice (P : Option Nat → Type) (d : P none) (g : (n : Nat) → P (some n))\\n    (x : Option Nat) : P x :=\\n  match x with\\n  | none => d\\n  | some n => d\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef quoteNat : Expr := q(ℕ)\\ntheorem quoteCorrect : quoteNat = Lean.Expr.const (Lean.Name.str Lean.Name.anonymous \"Nat\") List.nil := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef quoteNat : Expr := q(ℕ)\\ntheorem quoteCorrect : quoteNat = Lean.Expr.const (Lean.Name.str Lean.Name.anonymous \"Int\") List.nil := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef quoteNat : Expr := q(Nat.succ)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef quoteNat : Expr := q(DoesNotExist)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef quoteNat : Expr := q(Nat)\\ntheorem quoteSame : quoteNat = q(ℕ) := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Positivity.Core\\nopen Lean Meta Qq\\ndef quoteNat : Expr := q(Nat)\\ntheorem quoteSame : quoteNat = q(Int) := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.Cyclotomic.Basic\\nimport Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen NumberField IntermediateField\\nnoncomputable section\\ndef cycloCarrier (e : ℕ) (L : Type) [Field L] [NumberField L] (a : L) : Prop :=\\n  IsCyclotomicExtension {2 ^ (e + 2)} ℚ ℚ⟮a⟯ ∧ (∀ x : ℚ⟮a⟯, x ∈ maximalRealSubfield ℚ⟮a⟯ ↔ (x : L) ∈ ℚ⟮a⟯)\\ndef onField (L : Type) [Field L] [NumberField L] (S : IntermediateField ℚ L) (f : L → L) : Prop := ∀ x ∈ S, f x = x\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nnoncomputable section\\ndef onField (L : Type) [Field L] [NumberField L] (S : IntermediateField ℚ L) (f : Bool → L) : Prop := ∀ x ∈ S, f x = x\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib\\nnoncomputable section\\nabbrev UnitQuot (e : ℕ) : Type := Units (ZMod (2 ^ (e + 2))) ⧸ Subgroup.zpowers (-1 : Units (ZMod (2 ^ (e + 2))))\\ndef quotientEquiv (e : ℕ) : Prop := ∃ f : Multiplicative (ZMod (2 ^ e)) ≃* UnitQuot e, f (Multiplicative.ofAdd 1) = 1\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nnoncomputable section\\nabbrev UnitQuot (e : ℕ) : Type := Units (ZMod (2 ^ (e + 2))) ⧸ Subgroup.zpowers (-1 : Units (ZMod (2 ^ (e + 2))))\\ndef quotientEquiv (e : ℕ) : Prop := ∃ f : Multiplicative (ZMod (2 ^ e)) ≃* UnitQuot e, f true = 1\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Init.Data.Option.Basic\\ndef casesMaybe (x : Option Nat) : Nat :=\\n  match x with\\n  | none => 0\\n  | some n => n\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Init.Data.Option.Basic\\ndef casesMaybe (x : Option Nat) : Nat :=\\n  match x with\\n  | none => 0\\n  | some n => True\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Init.Data.Option.Basic\\ndef casesMaybe (x : Option Nat) : Nat :=\\n  match x with\\n  | none => 0\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Init.Data.Option.Basic\\ndef casesMaybe (x : Option Nat) : Nat :=\\n  match x with\\n  | none => True\\n  | some n => n\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Init.Data.Option.Basic\\ndef casesMaybe (x : Option Nat) : Nat :=\\n  match x with\\n  | none => 0\\n  | none n => n\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Init.Data.Option.Basic\\ndef useFallback (d : Nat) (x : Option (Option Nat)) : Nat :=\\n  match x with\\n  | none => d\\n  | some y => match y with\\n    | none => d\\n    | some v => v\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\ndef carrier (n : ℕ) := Fin n\\nabbrev Tagged (n : ℕ) := Multiplicative (carrier n)\\ndef liftTag (n : ℕ) (x : carrier n) : Tagged n := Multiplicative.ofAdd x\\ntheorem taggedSum (n : ℕ) [AddCommGroup (carrier n)] (x y : carrier n) : liftTag n (x + y) = liftTag n x * liftTag n y := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\ndef carrier (n : ℕ) := Fin n\\nabbrev Tagged (n : ℕ) := Multiplicative (carrier n)\\ndef liftTag (n : ℕ) (x : carrier n) : Tagged n := Multiplicative.ofAdd x\\ntheorem taggedSum (n : ℕ) [AddCommGroup (carrier n)] (x y : carrier n) : liftTag n (x + y) = liftTag n x := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef identityMap : ℤ →* ℤ where\\n  toFun x := x\\n  map_one'\\'' := by rfl\\n  map_mul'\\'' x y := by rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef identityMap : ℤ →* ℤ where\\n  toFun x := 0\\n  map_one'\\'' := by rfl\\n  map_mul'\\'' x y := by rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.GroupWithZero.Units.Fintype\\nimport Mathlib.SetTheory.Cardinal.Finite\\nimport Mathlib.Data.Fintype.Basic\\ntheorem nestedCard : Nat.card (ℤˣ × ℤˣ) = 4 := by\\n  have h : Nat.card (ℤˣ × ℤˣ) = 4 := by\\n    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units_int]\\n  exact h\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.GroupWithZero.Units.Fintype\\nimport Mathlib.SetTheory.Cardinal.Finite\\nimport Mathlib.Data.Fintype.Basic\\ntheorem nestedCard : Nat.card (ℤˣ × ℤˣ) = 5 := by\\n  have h : Nat.card (ℤˣ × ℤˣ) = 4 := by\\n    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units_int]\\n  exact h\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'theorem showRight (a : Nat) : a = a := by\\n  show a = _\\n  rfl\\n' | ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'theorem showRight (a : Nat) : a = a := by\\n  show 0 = _\\n  rfl\\n' | ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\ndef tagIt (A : Type) (x : A) : Multiplicative A := Multiplicative.ofAdd x\\ntheorem bijTag (A : Type) : Function.Bijective (tagIt A) := by\\n  exact Multiplicative.ofAdd.bijective\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\ndef tagIt (A : Type) (x : A) : Multiplicative A := Multiplicative.ofAdd x\\ntheorem bijTag (A : Type) : False := by\\n  exact Multiplicative.ofAdd.bijective\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'theorem firstId (n : Nat) : n = n := rfl\\n@[simp] theorem nextId (n : Nat) : n = n := rfl\\n' | ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'theorem firstId (n : Nat) : n = n := rfl\\n@[simp] theorem nextId (n : Nat) : n = 0 := rfl\\n' | ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\ndef carrier (n : ℕ) := Fin n\\ndef plusAt (n : ℕ) [AddCommGroup (carrier n)] (x y : carrier n) : carrier n := x + y\\ntheorem plusAtDef (n : ℕ) [AddCommGroup (carrier n)] (x y : carrier n) : plusAt n x y = x + y := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\ndef carrier (n : ℕ) := Fin n\\ndef plusAt (n : ℕ) [AddCommGroup (carrier n)] (x y : carrier n) : carrier n := x + y\\ntheorem plusAtDef (n : ℕ) [AddCommGroup (carrier n)] (x y : carrier n) : plusAt n x y = x := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\nabbrev Tagged (A : Type) := Multiplicative A\\ndef unwrapAdd (A : Type) (a : Tagged A) : A := a.toAdd\\ndef taggedProduct (A : Type) [AddCommGroup A] (x y : Tagged A) : Tagged A := x * y\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\nabbrev Tagged (A : Type) := Multiplicative A\\ndef unwrapAdd (A : Type) (a : Tagged A) : Nat := a.toAdd\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Complex.Basic\\ndef mapsIn (S : Set (ℂ →+* ℂ)) (f : ℂ →+* ℂ) : Prop := f ∈ S\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Complex.Basic\\ndef wrongMaps (S : Set (ℂ →+* ℂ)) (f : ℕ) : Prop := f ∈ S\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c 'printf "universe u v\\ndef pickLeft (A : Type u) (B : Type v) (a : A) (b : B) : A := a\\ntheorem leftNat (x : Nat) : pickLeft Nat Prop x True = x := rfl\\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "universe u v\\ndef pickWrong (A : Type u) (B : Type v) (a : A) (b : B) : A := b\\n" | ./build/tlean --stdin'
  run_expect_rc 0 bash -c 'printf "theorem twoSquared : 2 * 2 = 4 := rfl\\n" | ./build/tlean --stdin'
  run_expect_rc 0 bash -c 'printf "theorem zeroProduct : 8 * 0 = 0 := rfl\\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "theorem wrongProduct : 7 * 3 = 20 := rfl\\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "theorem wrappedProduct : 4294967296 * 4294967296 = 0 := rfl\\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "theorem wrappedSum : 18446744073709551615 + 1 = 0 := rfl\\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "theorem wrappedSucc : Nat.succ 18446744073709551615 = 0 := rfl\\n" | ./build/tlean --stdin'
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nnoncomputable section\\ndef restrictRing (L : Type) [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : L →+* L := (σ : L →+* L)\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nnoncomputable section\\ndef restrictRing (L : Type) [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : L →+* ℂ := (σ : L →+* ℂ)\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\ndef Slot (n : ℕ) : Type := Fin n\\ninstance (n : ℕ) : DecidableEq (Slot n) := inferInstanceAs (DecidableEq (Fin n))\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\ndef Slot (n : ℕ) : Type := Fin n\\ninstance (n : ℕ) : DecidableEq (Slot n) := inferInstanceAs (DecidableEq Bool)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.Ideal.Pointwise\\nopen NumberField Ideal\\nopen scoped Pointwise\\ndef stableAtHole : Prop := ∀ (L : Type) [Field L] [NumberField L] (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (span {(3 : ℤ)})] (σ : Gal(L/ℚ)), σ ∈ MulAction.stabilizer _ P\\ntheorem reuseStable : stableAtHole = stableAtHole := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.Ideal.Pointwise\\nopen NumberField Ideal\\nopen scoped Pointwise\\ndef stableAtHole : Prop := ∀ (L : Type) [Field L] [NumberField L] (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (span {(3 : ℤ)})] (σ : Gal(L/ℚ)), σ ∈ MulAction.stabilizer _ P\\ntheorem reuseStable : stableAtHole = False := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c 'printf "theorem applyName (p : Nat → Prop) (h : ∀ n, p n) (x : Nat) : p x := by\\n  apply h x\\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "theorem wrongName (p : Nat → Prop) (h : ∀ n, p n) (x y : Nat) : p y := by\\n  apply h x\\n" | ./build/tlean --stdin'
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\ntheorem useInjective (f : Nat → Nat) (h : Function.Injective f) (x y : Nat) (p : f x = f y) : x = y := by\\n  apply h\\n  exact p\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\ndef scaleNat {A : Type} [AddCommGroup A] (s : ℕ) (a : A) : A := s • a\\ntheorem scaleNatDef {A : Type} [AddCommGroup A] (s : ℕ) (a : A) : scaleNat s a = s • a := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.OrderOfElement\\ndef scaleNat {A : Type} [AddCommGroup A] (s : ℕ) (a : A) : A := s • a\\ntheorem scaleNatDef {A : Type} [AddCommGroup A] (s : ℕ) (a : A) : scaleNat s a = a := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c 'printf "def myId (n : Nat) : Nat := n\ntheorem myIdEq (n : Nat) : myId n = n := rfl\ntheorem useId (x : Nat) : myId x = x := by\n  rw [myIdEq]\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "def myId (n : Nat) : Nat := n\ntheorem myIdEq (n : Nat) : myId n = n := rfl\ntheorem useId (x : Nat) : myId x = 0 := by\n  rw [myIdEq]\n" | ./build/tlean --stdin'
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\ntheorem boundedRem (u n : ℕ) (hu : u < n) : u %% n = u := by\\n  rw [Nat.mod_eq_of_lt hu]\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.Ideal.Pointwise\\nopen NumberField Ideal\\nopen scoped Pointwise\\ndef stableAtHole : Prop := ∀ (L : Type) [Field L] [NumberField L] (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (span {(3 : ℤ)})] (σ : Gal(L/ℚ)), σ ∈ MulAction.stabilizer _ P\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.Ideal.Pointwise\\nopen NumberField Ideal\\nopen scoped Pointwise\\ndef stableAtHole : Prop := ∀ (L : Type) [Field L] [NumberField L] (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (span {(3 : ℤ)})] (σ : Gal(L/ℚ)), σ ∈ MulAction.stabilizer _ P ∧ (σ : ℕ) = 0\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c 'printf "@[simp] theorem fact (p : Prop) : p → p := fun h => h\ntheorem viaSimp : ∀ p : Prop, p → p := by\n  simp\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "@[simp] theorem falseFact (p : Prop) : p → False := fun h => h\n" | ./build/tlean --stdin'
  run_expect_rc 1 bash -c 'printf "@[unknown] theorem fact (p : Prop) : p → p := fun h => h\n" | ./build/tlean --stdin'
  run_expect_rc 0 bash -c "printf 'def Carrier (n : Nat) : Type := Nat\\nstructure Width where\\n  ord : Nat\\nnamespace Width\\nvariable (v : Width)\\ndef fixed : Nat := 3\\ndef A : Type := Carrier v.ord\\ndef named (v : Nat) : Nat := v\\ndef idLocal (x : v.A) : v.A := x\\nend Width\\ndef unchanged : Nat := Width.fixed\\ndef shadowTest : Nat := Width.named 4\\n' | ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'def Carrier (n : Nat) : Type := Nat\\nstructure Width where\\n  ord : Nat\\nnamespace Width\\nvariable (v : Width)\\ndef fixed : Nat := 3\\ndef A : Type := Carrier v.ord\\ndef named (v : Nat) : Nat := v\\ndef idLocal (x : v.A) : v.A := x\\nend Width\\ndef unchanged : Nat := Width.fixed\\ndef shadowTest : Nat := Width.named True\\n' | ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\nimport Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nnoncomputable section\\nabbrev Deck (e : ℕ) : Type :=\\n  (ZMod (2 ^ (e + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (e + 2)))ˣ)\\ndef Slot (n : ℕ) : Type := Fin n\\n\\ninstance (n : ℕ) : Fintype (Slot n) := inferInstanceAs (Fintype (Fin n))\\ninstance (n : ℕ) : DecidableEq (Slot n) := inferInstanceAs (DecidableEq (Fin n))\\n\\nstructure LocalMap where\\n  e : ℕ\\n\\n  ord : ℕ\\n  grp : AddCommGroup (Slot ord)\\n  h0 : letI := grp; Slot ord →+ Additive (Deck e)\\n  onto : Function.Surjective h0\\n  gen0 : Slot ord\\n  reflect : letI := grp; ∀ k : ℤ, h0 (k • gen0) = 0 → k • gen0 = 0\\n\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\nimport Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nnoncomputable section\\nabbrev Deck (e : ℕ) : Type :=\\n  (ZMod (2 ^ (e + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (e + 2)))ˣ)\\ndef Slot (n : ℕ) : Type := Fin n\\n\\ninstance (n : ℕ) : Fintype (Slot n) := inferInstanceAs (Fintype (Fin n))\\ninstance (n : ℕ) : DecidableEq (Slot n) := inferInstanceAs (DecidableEq (Fin n))\\n\\nstructure LocalMap where\\n  e : ℕ\\n\\n  ord : ℕ\\n  grp : AddCommGroup (Slot ord)\\n  h0 : letI := grp; Slot ord →+ Additive (Deck e)\\n  onto : Function.Surjective h0\\n  gen0 : Slot ord\\n  reflect : letI := grp; ∀ k : ℤ, h0 (k • gen0) = 0 → k • gen0 = True\\n\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nnoncomputable section\\nabbrev Fiber (e : ℕ) := (ZMod (2 ^ (e + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (e + 2)))ˣ)\\ndef fiberPower (e : ℕ) (x : Fiber e) (k : ℕ) : Fiber e := x ^ k\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nnoncomputable section\\nabbrev Fiber (e : ℕ) := (ZMod (2 ^ (e + 2)))ˣ ⧸ Subgroup.zpowers (-1 : (ZMod (2 ^ (e + 2)))ˣ)\\ndef fiberPower (e : ℕ) (x : Fiber e) (k : ℕ) : Bool := x ^ k\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\nimport Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nstructure PairMap where\\n  A : Type\\n  grp : AddCommGroup A\\n  h : letI := grp; A →+ A\\n  onto : Function.Surjective h\\n  x : A\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\nimport Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nstructure PairMap where\\n  A : Type\\n  grp : AddCommGroup A\\n  h : letI := grp; A →+ A\\n  onto : Function.Surjective grp\\n  x : A\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\nstructure Tagged where\\n  tag : Nat\\n  width : Nat\\n  item : Fin width\\ndef getItem (t : Tagged) : Fin t.width := t.item\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Fintype.Basic\\nstructure Tagged where\\n  tag : Nat\\n  width : Nat\\n  item : Fin width\\ndef getItem (t : Tagged) : Fin t.tag := t.item\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nnoncomputable section\\ndef keepEquiv {L K : Type} [Field L] [Field K] [Algebra ℚ L] [Algebra ℚ K] (σ : L ≃ₐ[ℚ] K) : AlgEquiv ℚ L K := σ\\ndef chooseExample (h : ∃ n : ℕ, n = 0) : ℕ := Classical.choose h\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nnoncomputable section\\ndef keepEquiv {L K : Type} [Field L] [Field K] [Algebra ℚ L] [Algebra ℚ K] (σ : L ≃ₐ[ℚ] K) : AlgEquiv ℚ L L := σ\\ndef chooseExample (h : ∃ n : ℕ, n = 0) : ℕ := Classical.choose h\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nnoncomputable section\\ndef keepEquiv {L K : Type} [Field L] [Field K] [Algebra ℚ L] [Algebra ℚ K] (σ : L ≃ₐ[ℚ] K) : AlgEquiv ℚ L K := σ\\ndef chooseExample (h : ∃ n : ℕ, n = 0) : Bool := Classical.choose h\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen NumberField IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\ntheorem traceMember (ζ a b : L) : ζ + ζ⁻¹ ∈ joinFields ζ a b := (le_sup_right : traceField ζ ≤ pairField a b ⊔ traceField ζ) (mem_adjoin_simple_self ℚ _)\\ndef joinElem (ζ a b : L) : joinFields ζ a b := ⟨a, traceMember ζ a b⟩\\nabbrev joinSubfield (ζ a b : L) : Subfield (joinFields ζ a b) := maximalRealSubfield (joinFields ζ a b)\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\ntheorem pairFirst (ζ a b : L) : a ∈ joinFields ζ a b := (le_sup_left : pairField a b ≤ pairField a b ⊔ traceField ζ) (subset_adjoin ℚ _ (by simp))\\ntheorem pairSecond (ζ a b : L) : b ∈ joinFields ζ a b := (le_sup_left : pairField a b ≤ pairField a b ⊔ traceField ζ) (subset_adjoin ℚ _ (by simp))\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\ntheorem pairFirst (ζ a b : L) : a ∈ joinFields ζ a b := (le_sup_left : pairField a b ≤ pairField a b ⊔ traceField ζ) (subset_adjoin ℚ _ (by simp))\\ntheorem pairSecond (ζ a b : L) : ζ ∈ joinFields ζ a b := (le_sup_left : pairField a b ≤ pairField a b ⊔ traceField ζ) (subset_adjoin ℚ _ (by simp))\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\ntheorem traceMember (ζ a b : L) : ζ + ζ⁻¹ ∈ joinFields ζ a b := (le_sup_right : traceField ζ ≤ pairField a b ⊔ traceField ζ) (mem_adjoin_simple_self ℚ b)\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b}\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\nend\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nopen IntermediateField\\nnoncomputable section\\nvariable {L : Type*} [Field L] [Algebra ℚ L]\\ndef traceField (ζ : L) : IntermediateField ℚ L := ℚ⟮ζ + ζ⁻¹⟯\\ndef pairField (a b : L) : IntermediateField ℚ L := ℚ⟮a, b⟯\\ndef joinFields (ζ a b : L) : IntermediateField ℚ L := pairField a b ⊔ traceField ζ\\nend\\ndef escaped (x : L) : L := x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev PairGroup := Units ℤ × Units ℤ\\ndef firstChar : PairGroup →* Units ℤ := MonoidHom.fst (Units ℤ) (Units ℤ)\\ndef testKer : Subgroup PairGroup := firstChar.ker\\ntheorem testMem (x : PairGroup) : x ∈ testKer ↔ x.1 = 1 := by\\n  rw [testKer, MonoidHom.mem_ker]\\n  rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev PairGroup := Units ℤ × Units ℤ\\ndef firstChar : PairGroup →* Units ℤ := MonoidHom.fst (Units ℤ) (Units ℤ)\\ndef testKer : Subgroup PairGroup := firstChar.ker\\ntheorem testMem (x : PairGroup) : x ∈ testKer ↔ x.2 = 1 := by\\n  rw [testKer, MonoidHom.mem_ker]\\n  rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev PairGroup := Units ℤ × Units ℤ\\ndef firstChar : PairGroup →* Units ℤ := MonoidHom.fst (Units ℤ) (Units ℤ)\\ndef testKer : Subgroup PairGroup := firstChar.ker\\ntheorem testMem (x : PairGroup) : x ∈ testKer ↔ x.1 = 1 := by\\n  rw [firstChar, MonoidHom.mem_ker]\\n  rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev PairGroup := Units ℤ × Units ℤ\\ndef firstChar : PairGroup →* Units ℤ := MonoidHom.fst (Units ℤ) (Units ℤ)\\ndef testKer : Subgroup PairGroup := firstChar.ker\\ntheorem testMem (x : PairGroup) : x ∈ testKer ↔ x.1 = 1 := by\\n  rw [testKer, True.intro]\\n  rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.Index\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev UnitFactors (e : ℕ) : Type := Units (ZMod (2 ^ (e + 2))) ⧸ Subgroup.zpowers (-1 : Units (ZMod (2 ^ (e + 2))))\\nabbrev Signs : Type := Units ℤ × Units ℤ\\nabbrev Factors (e : ℕ) : Type := Signs × UnitFactors e\\ndef identityPair (e : ℕ) : Factors e := ((-1, 1), 1)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.Index\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev UnitFactors (e : ℕ) : Type := Units (ZMod (2 ^ (e + 2))) ⧸ Subgroup.zpowers (-1 : Units (ZMod (2 ^ (e + 2))))\\nabbrev Signs : Type := Units ℤ × Units ℤ\\nabbrev Factors (e : ℕ) : Type := Signs × UnitFactors e\\ndef identityPair (e : ℕ) : Factors e := ((-1, 1), True)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol\\ntheorem remSmall (x : ℕ) (h : x %% 21 = 3) : x %% 7 = 3 := by omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol\\ntheorem remWrong (x : ℕ) (h : x %% 15 = 3) : x %% 7 = 3 := by omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol\\ntheorem remDiff (x y : ℕ) (h : x %% 8 = 3 ∧ y %% 16 = 7 ∧ True) : x ≠ y := by\\n  obtain ⟨hx, hy, -⟩ := h\\n  exact by omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol\\ntheorem remFail (x y : ℕ) (h : x %% 8 = 3) (k : y %% 14 = 7) : x ≠ y := by omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.Ideal.Pointwise\\nimport Mathlib.RingTheory.Frobenius\\nopen NumberField Ideal\\nopen scoped Pointwise\\ndef tst : Prop := ∀ (L : Type) [Field L] [NumberField L] (P : Ideal (𝓞 L)) (σ : Gal(L/ℚ)), IsArithFrobAt ℤ σ P\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.Ideal.Pointwise\\nimport Mathlib.RingTheory.Frobenius\\nopen NumberField Ideal\\nopen scoped Pointwise\\ndef tst : Prop := ∀ (L : Type) [Field L] [NumberField L] (P : Ideal (𝓞 L)) (σ : Gal(L/ℚ)), IsArithFrobAt ℤ σ P ∧ (σ : ℕ) = 0\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\ndef unwrap (p : Units ℤ × ℕ) : ℤ := (p.1 : ℤ)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\ndef unwrap (p : Units ℤ × ℕ) : ℕ := (p.1 : ℕ)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.RamificationInertia.Galois\\nnoncomputable def degree (p : Ideal ℤ) : ℕ := p.inertiaDegIn ℤ\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.RamificationInertia.Galois\\nnoncomputable def degree (p : Ideal ℤ) : ℕ := p.inertiaDegIn True\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.Ideal.Pointwise\\nopen NumberField Ideal\\nopen scoped Pointwise\\ndef stableAt : Prop := ∀ (L : Type) [Field L] [NumberField L] (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (span {(3 : ℤ)})] (σ : Gal(L/ℚ)), σ ∈ MulAction.stabilizer Gal(L/ℚ) P\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.Ideal.Pointwise\\nopen NumberField Ideal\\nopen scoped Pointwise\\ndef stableAt : Prop := ∀ (L : Type) [Field L] [NumberField L] (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (span {(3 : ℤ)})] (σ : Gal(L/ℚ)), σ ∈ MulAction.stabilizer Gal(L/ℚ) P ∧ (σ : ℕ) = 0\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.Basic\\nopen NumberField\\ndef isPrimeIdeal (L : Type) [Field L] [NumberField L] : Prop := ∀ P : Ideal (𝓞 L), P.IsPrime\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.Basic\\nopen Ideal\\ndef isPrimeIdeal (L : Type) [Field L] [NumberField L] : Prop := ∀ P : Ideal (𝓞 L), P.IsPrime\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.Basic\\nopen scoped NumberField\\ndef isPrimeIdeal (L : Type) [Field L] [NumberField L] : Prop := ∀ P : Ideal (𝓞 L), P.IsPrime\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.RingTheory.Ideal.Pointwise\\nopen Ideal\\ndef testAction (M R : Type) [Monoid M] [Semiring R] [MulSemiringAction M R] (I : Ideal R) (g : M) : Prop := g • I = I\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.RingTheory.Ideal.Pointwise\\nopen scoped Pointwise\\ndef testAction (M R : Type) [Monoid M] [Semiring R] [MulSemiringAction M R] (I : Ideal R) (g : M) : Prop := g • I = I\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.RingTheory.Ideal.Pointwise\\nopen scoped Pointwise\\ndef testAction (M R : Type) [Monoid M] [Semiring R] [MulSemiringAction M R] (I : Ideal R) (g : M) : Prop := g • True = I\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Complex.Basic\\ndef toComplex (K : Type) [Field K] (f : K →+* ℂ) (x : K) : ℂ := starRingEnd ℂ (f x)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Complex.Basic\\ndef wrongRing (K : Type) [Field K] (f : K →+* ℂ) (x : Prop) : ℂ := f x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.CMField\\nopen NumberField\\ndef realDegree (K : Type) [Field K] [NumberField K] : ℕ := Module.finrank ℚ (maximalRealSubfield K)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Complex.Basic\\ndef badReturn (x : Prop) : ℂ := starRingEnd ℂ x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.NumberField.Basic\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots\\ndef rootTest {L : Type} [Field L] {z : L} (h : IsPrimitiveRoot z 2) : L := z\\ndef testRoot : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : L) (h : IsPrimitiveRoot z 2 ∧ True), ∀ (σ τ : Gal(L/ℚ)), rootTest h.1 = z\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.Basic\\nimport Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots\\ndef rootTest {L : Type} [Field L] {z : L} (h : IsPrimitiveRoot z 2) : L := z\\ndef testRoot : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : L) (h : IsPrimitiveRoot z 2 ∧ True), ∀ (σ τ : Gal(L/ℚ)), rootTest h.2 = z\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib\\ndef fieldDegree (L : Type) [Field L] [NumberField L] : ℕ := Module.finrank ℚ L\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.NumberTheory.NumberField.Basic\\ndef noModule (L : Type) [AddCommMonoid L] : ℕ := Module.finrank ℚ L\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Nat.Prime.Defs\\ntheorem splitFour (p q r s : Prop) (h : p ∧ q ∧ r ∧ s) : p ∧ q ∧ r ∧ s := by\\n  obtain ⟨a,b,c,d⟩ := h\\n  refine ⟨a,b,?_,?_⟩ <;> assumption\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Nat.Prime.Defs\\ntheorem residues (x y : Nat) (h : x %% 6 = 1 ∧ y %% 6 = 5) : x ≠ y ∧ x ≠ 2 ∧ y ≠ 2 := by\\n  obtain ⟨a,b⟩ := h\\n  refine ⟨?_,?_,?_⟩ <;> omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Nat.Prime.Defs\\ntheorem sameR (x : Nat) (a : x %% 8 = 3) : x ≠ 3 := by omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Nat.Prime.Defs\\ntheorem diffM (x y : Nat) (a : x %% 8 = 7) (b : y %% 4 = 3) : x ≠ y := by omega\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Nat.Prime.Defs\\ntheorem missing (p q : Prop) (h : p) : p ∧ q := by\\n  refine ⟨?_,?_⟩ <;> assumption\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Nat.Prime.Defs\\ntheorem extra (p q : Prop) (h : p ∧ q) : p := by\\n  obtain ⟨a,b,c⟩ := h\\n  exact a\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nimport Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots\\ndef sid {L : Type*} [Field L] [Algebra ℚ L] (σ : Gal(L/ℚ)) (a : L) : L := a\\ndef use {L : Type*} [Field L] [Algebra ℚ L] (σ : Gal(L/ℚ)) (a : L) : L := sid σ a\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nimport Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots\\ndef applyHom {L : Type*} [Field L] (f : L →* Nat) (x : L) : Nat := f x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nimport Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots\\ndef badHom {L : Type*} [Field L] (f : L →* Nat) (x : Prop) : Nat := f x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\nimport Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots\\ndef autoPow {L : Type*} [Field L] [Algebra ℚ L] {ζ : L} (h : IsPrimitiveRoot ζ 2) (σ : Gal(L/ℚ)) : Units (ZMod 2) := h.autToPow ℚ σ\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\ndef useGal {L : Type*} [Field L] [Algebra ℚ L] (σ : Gal(L/ℚ)) (x : L) : L := σ x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\ndef badGal {L : Type*} [Field L] [Algebra ℚ L] (σ : Gal(L/ℚ)) (x : Prop) : L := σ x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\ndef noAlgebra {L : Type*} [Field L] (σ : Gal(L/ℚ)) : Prop := True\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.FieldTheory.Galois.Notation\\nimport Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\ndef badSlash {L : Type*} [Field L] [Algebra ℚ L] (σ : Gal(L,ℚ)) : Prop := True\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs\\ndef badField {L : Type*} [Field L] [Algebra ℚ L] (a : L) (b : Prop) : Prop := IntermediateField.adjoin ℚ {a, b} = ⊤\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots\\ndef rootPower {L : Type*} [Field L] (a : L) : Prop := IsPrimitiveRoot a 2 ∧ a ^ 2 = a\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Field.Defs\\ndef missingNeg {L : Type*} (x : L) : L := -x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'def sharedStar (A B : Type*) : Prop := A = B\\n' | ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'def starId {A : Type*} (a : A) : A := a\\ndef useStar : Nat := starId 2\\n' | ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'def distinctStar (A : Type*) (B : Type*) : Prop := A = B\\n' | ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'def badStar {A : Type*] : Prop := True\\n' | ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.Commutator.Basic\\nopen scoped commutatorElement\\ndef scopedBr (G : Type) [Group G] (a b : G) : G := ⁅a, b⁆\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.Commutator.Basic\\ndef noScope (G : Type) [Group G] (a b : G) : G := ⁅a, b⁆\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.Commutator.Basic\\nopen scoped commutatorElement\\ndef noGroupBr (G : Type) (a b : G) : G := ⁅a, b⁆\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.GroupTheory.Commutator.Basic\\ndef oneEq (H : Type) [Group H] (x : H) : Prop := x = 1\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.Index\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev TripleUnits (n : Nat) : Type := Units (ZMod (2 ^ n)) × Units Int × Units Int\\nabbrev Factor (s : Nat) : Type := TripleUnits (s + 2) ⧸ Subgroup.zpowers ((-1, 1, 1) : TripleUnits (s + 2))\\ndef factorEquiv : Prop := ∀ s : Nat, Nonempty (Factor s ≃* Multiplicative (ZMod (2 ^ s)) × Units Int × Units Int)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\nabbrev HiddenCarrier (T : Type) := T\\ndef noGroup (T : Type) : Type := HiddenCarrier T ≃* T\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Bracket\\ndef br (A B : Type) [Bracket A B] (x : A) (y : B) : B := ⁅x, y⁆\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Bracket\\ndef br (A B : Type) [Bracket A B] (x : A) (y : B) : B := ⁅x y⁆\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Bracket\\ndef br (A B : Type) (x : A) (y : B) : B := ⁅x, y⁆\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef ontoHom (H G : Type) [Monoid H] [Monoid G] (π : H →* G) : Prop := Function.Surjective π\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef nestedMem (D : Subgroup (Units Int)) : Prop := ∀ x ∈ D, ∀ y ∈ D, x * y = y * x\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef badFn (π : Units Int →* Units Int) : Prop := Nat.succ π = 1\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef badMem (D : Subgroup (Units Int)) : Prop := ∀ x ∈ D, Nat.succ x = 1\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef fiber {i j : Nat} (h : i ≤ j) : Subgroup (Units Int) := ⊤\\ndef carrierTest (i j : Nat) (h : i ≤ j) : Prop := Nat.card (fiber h) = 1\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef fiber {i j : Nat} (h : i ≤ j) : Subgroup (Units Int) := ⊤\\ndef carrierTest (i j : Nat) (h : i ≤ j) : Prop := Nonempty (fiber h ≃* Units Int)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef fiber {i j : Nat} (h : i ≤ j) : Subgroup (Units Int) := ⊤\\ndef carrierTest (i j : Nat) (h : i ≤ j) : Prop := Nonempty (Units Int ≃* fiber h)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef fiber {i j : Nat} (h : i ≤ j) : Subgroup (Units Int) := ⊤\\ndef carrierTest (i j : Nat) (h : i ≤ j) : Prop := Nat.succ (fiber h) = 1\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.ZMod.Units\\nimport Mathlib.GroupTheory.QuotientGroup.Basic\\ndef fiber {i j : Nat} (h : i ≤ j) : Subgroup (Units Int) := ⊤\\ndef carrierTest (i j : Nat) (h : i ≤ j) : Prop := Nonempty (i ≃* Units Int)\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ndef missingMul (G H : Type) : Type := G ≃* H\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\ntheorem wrongJoin (x y : Nat) : x ⊔ y = x := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Init\\ntheorem wrongDiff (n m p : Nat) : n - m - p = n - (m - p) := rfl\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.GroupTheory.QuotientGroup.Basic\\nimport Mathlib.GroupTheory.OrderOfElement\\ndef badOrder (G : Type) [Group G] (H : Subgroup G) (x : Bool) : Prop := orderOf (QuotientGroup.mk (s := H) x) = 2\\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Logic.ExistsUnique\ndef singleNat : Prop := ∃! n : ℕ, n = 0\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Logic.ExistsUnique\ndef badUnique : Prop := ∃! n : ℕ, n + 1\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Topology.Algebra.InfiniteSum.Defs\nimport Mathlib.Topology.Instances.Real.Lemmas\nnoncomputable def series (f : ℕ → ℝ) : ℝ := ∑\\x27 n, f n\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Complex.Basic\n#check @Complex\n#check @Real\n#check @Complex.re\n#check @NeZero\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.LSeries.RiemannZeta\nimport Mathlib.NumberTheory.LSeries.DirichletContinuation\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\n#check @riemannZeta\n#check @HurwitzZeta.hurwitzZeta\n#check @Complex\n#check @Real\n#check @Complex.re\n#check @NeZero\n#check @DirichletCharacter\n#check @DirichletCharacter.LFunction\n#check @DirichletCharacter.IsPrimitive\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.BigOperators.Group.Finset.Defs\nimport Mathlib.Order.Interval.Finset.Nat\ndef sum1 (m : ℕ) (f : ℕ → ℕ) : ℕ := ∑ n ∈ Finset.Icc 1 m, f n\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt\nopen ArithmeticFunction\ndef l1 (n : ℕ) : ℝ := Λ n\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.Order.Floor.Defs\nimport Mathlib.Data.Real.Archimedean\ndef fl_int (x : ℝ) : ℤ := ⌊x⌋\ndef fl_nat (x : ℝ) : ℕ := ⌊x⌋₊\ndef fl_nat_exp (x : ℝ) : ℕ := Nat.floor x\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.BigOperators.Group.Finset.Defs\nimport Mathlib.Order.Interval.Finset.Nat\nimport Mathlib.Algebra.Order.Floor.Defs\nimport Mathlib.Data.Real.Archimedean\ndef s_nocast (f : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (x / n - 1)\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.Harmonic.EulerMascheroni\nimport Mathlib.NumberTheory.LSeries.RiemannZeta\nimport Mathlib.NumberTheory.LSeries.DirichletContinuation\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\ndef d_nz (N : ℕ) [NeZero N] : Prop := True\ndef lf_no_ty {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) := DirichletCharacter.LFunction χ s\ndef gf_lf_sre {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℝ := (DirichletCharacter.LFunction χ s).re\ndef lf_1_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℝ := (DirichletCharacter.LFunction χ 1).re\ndef lf_asc_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℝ := ((DirichletCharacter.LFunction χ s : ℂ)).re\ndef gf_div_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℝ := Real.eulerMascheroniConstant + (DirichletCharacter.LFunction χ 1 / DirichletCharacter.LFunction χ 1).re\ndef gf_div_cre {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℝ := Real.eulerMascheroniConstant + Complex.re (DirichletCharacter.LFunction χ 1 / DirichletCharacter.LFunction χ 1)\ndef G_live {N : ℕ} [NeZero N] (S : DirichletCharacter ℂ N → ℝ → ℝ) (gammaF : DirichletCharacter ℂ N → ℝ) (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ := S χ x - x * Real.log x + (1 + gammaF χ) * x\ndef RHofG {N : ℕ} [NeZero N] (G : DirichletCharacter ℂ N → ℝ → ℝ) (χ : DirichletCharacter ℂ N) : Prop := (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ ((1 : ℝ) / 2 + ε) ≤ G χ x) → RiemannHypothesis ∧ ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.DirichletCharacter.Basic\nimport Mathlib.Data.Complex.Basic\ndef mc_id (R S : Type) [CommMonoid R] [CommMonoidWithZero S] (χ : MulChar R S) : MulChar R S := χ\ndef chi_im {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ := (χ n).im\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\nimport Mathlib.Data.Complex.Basic\nopen ArithmeticFunction in\ndef LamF {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ := Λ n * (1 + (χ n).re)\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\nimport Mathlib.Data.Complex.Basic\nimport Mathlib.Algebra.BigOperators.Group.Finset.Defs\nimport Mathlib.Order.Interval.Finset.Nat\nimport Mathlib.Algebra.Order.Floor.Defs\nimport Mathlib.Data.Real.Archimedean\nopen ArithmeticFunction in\ndef LamF {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ := Λ n * (1 + (χ n).re)\ndef S {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, LamF χ n * (x / n - 1)\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.Harmonic.EulerMascheroni\nimport Mathlib.Analysis.Calculus.Deriv.Basic\n#check Real.eulerMascheroniConstant\n#check @deriv\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Analysis.Normed.Field.Basic\ntheorem nf4 : (@AddCommGroup.toAddCommMonoid Real Real.instAddCommGroup) = (@Semiring.toAddCommMonoid Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real (@NormedField.toField Real Real.normedField))))) := rfl\ntheorem nf3_one : (@Zero.zero Real Real.instZero) = (@Zero.zero Real (@MulZeroClass.toZero Real (@NonUnitalNonAssocSemiring.toMulZeroClass Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring Real (@Semiring.toNonAssocSemiring Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real (@NormedField.toField Real Real.normedField))))))))) := rfl\ntheorem nf2 : Real.instField = (@NormedField.toField Real Real.normedField) := rfl\ntheorem nf3 : Real.semiring = (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real (@Field.toSemifield Real (@NormedField.toField Real Real.normedField)))) := rfl\ntheorem iso3 : (@Field.toInv Real Real.instField) = (@Field.toInv Real (@NormedField.toField Real Real.normedField)) := rfl\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.LegendreSymbol.ZModChar\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\ndef cmwz_h (A : Type) [c : CommMonoidWithZero A] : CommMonoidWithZero A := c\ntheorem cmwz_int : cmwz_h Int = @CommSemiring.toCommMonoidWithZero Int Int.instCommSemiring := rfl\ndef q4_chi4 : DirichletCharacter Int 4 := ZMod.χ₄\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Real.Basic\nimport Mathlib.Algebra.Module.Defs\ndef mod_g (R : Type) (s : Semiring R) (a : AddCommGroup R) (m : @Module R R s (@AddCommGroup.toAddCommMonoid R a)) : Nat := 0\ndef mod_l3_noat : Nat := mod_g ℝ Real.semiring Real.instAddCommGroup (@Semiring.toModule ℝ Real.semiring)\ndef mod_l5 : @Module ℝ ℝ Real.semiring (@AddCommGroup.toAddCommMonoid ℝ Real.instAddCommGroup) := Semiring.toModule\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Complex.Basic\nimport Mathlib.Algebra.Module.Defs\ndef mod_hc (R : Type) [Semiring R] [AddCommGroup R] [m : Module R R] : Module R R := m\ndef mod_synth_cc := mod_hc ℂ\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.LSeries.DirichletContinuation\nimport Mathlib.Analysis.Calculus.Deriv.Basic\nnoncomputable def deriv_cc_id : ℂ := deriv (fun (z : ℂ) => z) 1\nnoncomputable def gf_deriv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ := deriv (DirichletCharacter.LFunction χ) 1\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.LegendreSymbol.ZModChar\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\nimport Mathlib.Data.Complex.Basic\nopen Complex\ndef quadraticCharFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.LSeries.DirichletContinuation\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\nimport Mathlib.Data.Complex.Basic\nopen Complex\ndef checkCoe : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (σ : ℝ), DirichletCharacter.LFunction χ σ ≠ 0\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic\nimport Mathlib.FieldTheory.Finite.Basic\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\nimport Mathlib.Data.Complex.Basic\nopen Complex\ninstance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩\ndef quadraticCharThree : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)\ndef quadraticCharacterMod7 : DirichletCharacter ℂ 7 := (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Nat.Prime.Defs\nimport Mathlib.Tactic.NormNum.Prime\ninstance bad_p4 : Fact (Nat.Prime 4) := ⟨by norm_num⟩\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.BigOperators.Group.Finset.Basic\nimport Mathlib.Data.Real.Basic\ndef test_sum (ι : Type) [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ENat.Basic\ndef test_top : ENat := ⊤\ndef test_bot : ENat := ⊥\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Rat.Lemmas\ndef widen (n : Nat) (i : Fin (n - 1)) : Fin n := ⟨i.1, by omega⟩\ndef offset (n : Nat) (i : Fin (n - 1)) : Fin n := ⟨i.1 + 1, by omega⟩\ndef lastIndex (n : Nat) (h : 0 < n) : Fin n := ⟨n - 1, by omega⟩\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ndef integerEquality (x : ℚ) : Prop := ∃ z : ℤ, x = z\ndef halfInteger (x : ℚ) : Prop := ∃ z : ℤ, x = z + 1 / 2\ntheorem castBound (n : ℕ) : (0 : ℚ) ≤ n := by positivity\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ntheorem falseBound (n : ℕ) : (0 : ℚ) < (n : ℚ) := by positivity\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ntheorem falseEq (n : ℕ) : (0 : ℚ) = (n : ℚ) := by positivity\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ntheorem falseCast (x : ℚ) (z : ℤ) : x = z := rfl\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ntheorem negRev (a b : ℚ) (h : a < b) : -b < -a := by linarith\ntheorem gapRev (a b t : ℚ) (ht : 0 ≤ t) (h : (t + 3) / 2 ≤ a - b) : -a < -b := by linarith\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ntheorem test (a b t : ℚ) (ht : -5 ≤ t) (h : (t + 3) / 2 ≤ a - b) : -a < -b := by linarith\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ntheorem test (a b t : ℚ) (ht : 0 ≤ t) (h : (t + 3) / 2 ≤ b - a) : -a < -b := by linarith\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ntheorem test (a b t : ℚ) (ht : 0 ≤ t) (h : (t + 0) / 2 ≤ a - b) : -a < -b := by linarith\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Order.Field.Rat\ntheorem test (a b : ℚ) (h : a ≤ b) : -b < -a := by linarith\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Rat.Lemmas\ndef wrong (n : Nat) (i : Fin (n - 1)) : Fin n := ⟨i.1 + 2, by omega⟩\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Rat.Lemmas\ndef wrong (n : Nat) : Fin n := ⟨n - 1, by omega⟩\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Rat.Lemmas\ndef wrong (n : Nat) (i : Fin n) : Fin n := ⟨i.1 + 1, by omega⟩\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Fintype.Defs\nimport Mathlib.NumberTheory.LSeries.DirichletContinuation\nimport Mathlib.NumberTheory.DirichletCharacter.Basic\nimport Mathlib.Data.Complex.Basic\nopen Complex\ndef test_fi : Prop := ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) [∀ i, NeZero (N i)] (χ : (i : ι) → DirichletCharacter ℂ (N i)) (i : ι) (s : ℂ), DirichletCharacter.LFunction (χ i) s ≠ 0\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Analysis.Analytic.Order\nimport Mathlib.Analysis.Complex.Basic\ndef ns_cc [NormedSpace ℂ ℂ] : Nat := 0\ndef test_ns_cc : Nat := ns_cc\nnoncomputable def test_ao_surf (s : ℂ) := analyticOrderAt (fun z : ℂ => z) s\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'structure Phantom (α : Type) where\n  mk ::\naxiom p : Phantom Nat\ntheorem bad_se : Phantom.mk Bool = p := rfl\n' | ./build/tlean --stdin >/dev/null"
  if [ -f data/riemann_proof/src/Statements.lean ]; then
    run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean data/riemann_proof/src/Statements.lean >/dev/null"
  fi
  if [ -f data/riemann_proof/src/Formalism/Statement.lean ]; then
    run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean data/riemann_proof/src/Formalism/Statement.lean >/dev/null"
  fi
  if [ -f data/riemann_proof/src/Formalism/StatementOC.lean ]; then
    run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean data/riemann_proof/src/Formalism/StatementOC.lean >/dev/null"
  fi
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.Set.Basic\ndef propIteTest (n : ℕ) : ℕ := if n = 0 then 10 else 20\ndef propDiteTest (n : ℕ) : ℕ := if h : n = 0 then 0 else n\ndef negPrecTest (g : ℤ → ℤ) (x : ℤ) : ℤ := -g x\ndef memTest (S : Set ℕ) (x : ℕ) : Prop := x ∈ S\ndef bfaTest (S : Set ℕ) (P : ℕ → Prop) : Prop := ∀ x ∈ S, P x\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Data.ZMod.Basic\nimport Mathlib.Algebra.Ring.Units\nimport Mathlib.Data.Finset.Defs\nimport Mathlib.Data.Finset.Card\nimport Mathlib.Data.Finset.Image\nimport Mathlib.Data.Fintype.Card\nimport Mathlib.Data.ZMod.Units\nimport Mathlib.Data.Nat.Prime.Basic\nimport Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt\nopen Finset\ndef cmDualTest {l : ℕ} (Φ : Finset (ZMod l)ˣ) : Finset (ZMod l)ˣ := insert 1 ((Φ.erase 1).image (fun g => -g))\ndef cmMemTest {l : ℕ} (Φ : Finset (ZMod l)ˣ) (σ : (ZMod l)ˣ) : Prop := 1 ∈ Φ ∧ σ ∉ Φ\nopen Classical in def cmFilterTest (l : ℕ) [Fact l.Prime] : ℕ := (Finset.univ.filter (fun Φ : Finset (ZMod l)ˣ => 1 ∈ Φ)).card\ndef cmLetTest (a : ℕ) : Prop :=\n  let r := a + 1\n  0 ≤ r\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.Algebra.BigOperators.Group.Finset.Basic\nimport Mathlib.Algebra.BigOperators.Fin\nimport Mathlib.Algebra.Ring.Int.Parity\nimport Mathlib.Algebra.Order.BigOperators.Group.Finset\nlemma iffRwFwd (P Q : Prop) (h : P ↔ Q) : P ↔ Q := by rw [h]\nlemma iffRwRev (P Q : Prop) (h : P ↔ Q) : Q ↔ P := by rw [← h]\nlemma simpHp (p q : Prop) (hp : ¬ q) : ((p ↔ q) ↔ ¬ p) := by simp [hp]\nlemma simpOddZero : ¬ Odd (0 : ℕ) := by simp\nlemma simpSumZero (a : ℤ) : (Odd (∑ i ∈ Finset.range 0, a ^ i) ↔ Odd 0) := by simp\nlemma geom_odd (a : ℤ) (ha : Odd a) (n : ℕ) : (Odd (∑ i ∈ Finset.range n, a ^ i) ↔ Odd n) := by\n  induction n with\n  | zero => simp\n  | succ n ih =>\n    have hp : ¬ Even (a ^ n) := Int.not_even_iff_odd.mpr (ha.pow)\n    rw [Finset.sum_range_succ, Int.odd_add, ih]\n    simp [hp, Nat.odd_add_one]\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Ring.Int.Parity\nlemma badOddZero : Odd (0 : ℕ) := by simp\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Ring.Int.Parity\nlemma badIffSimp (p q : Prop) : ((p ↔ q) ↔ p) := by simp\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.Padics.PadicVal.Basic\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.NormNum\nlemma showByRfl (a : ℤ) : a = a := show a = a by rfl\nlemma nnOneSq : (1 : ℤ) ^ 2 = 1 := by norm_num\nlemma nnNegOneSq : (-1 : ℤ) ^ 2 = 1 := by norm_num\nlemma nnZeroAdd : (0 : ℤ) = 0 + 0 := by norm_num\nlemma linAddNegL (a : ℤ) (h : a + 1 = 0) : a = -1 := by linarith\nlemma linAddNegR (a b : ℤ) (h : a + b = 0) : b = -a := by linarith\nlemma linSubEq (a b : ℤ) (h : a - b = 0) : a = b := by linarith\nlemma ringSqSubOne (a : ℤ) : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring\nlemma ringSqSubSq (a b : ℤ) : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring\nlemma ringAddSubCancel (k : ℤ) : 2 * k + 1 - 1 = 2 * k := by ring\nlemma sq_split (a : ℤ) (ha2 : a ^ 2 ≠ 1) :\n    padicValInt 2 (a ^ 2 - 1) = padicValInt 2 (a - 1) + padicValInt 2 (a + 1) := by\n  have h1 : a - 1 ≠ 0 := by\n    intro h; apply ha2; rw [sub_eq_zero.mp h]; norm_num\n  have h2 : a + 1 ≠ 0 := by\n    intro h; apply ha2; rw [show a = -1 by linarith]; norm_num\n  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩\n  rw [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring, padicValInt.mul h1 h2]\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.NormNum\nlemma badNnOneSq : (1 : ℤ) ^ 2 = 2 := by norm_num\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Linarith\nlemma badLin (a : ℤ) (h : a + 1 = 0) : a = 1 := by linarith\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.Ring\nlemma badRingSq (a : ℤ) : a ^ 2 - 1 = (a - 1) * (a - 1) := by ring\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'lemma badShowBy : (1 : ℤ) = 2 := show (1 : ℤ) = 2 by rfl\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "printf 'import Mathlib.NumberTheory.Padics.PadicVal.Basic\nimport Mathlib.Algebra.Ring.Int.Parity\nimport Mathlib.Algebra.Ring.GeomSum\nimport Mathlib.Tactic.NormNum\nlemma dvdType (s : ℤ) : Prop := (2 : ℤ) ∣ s\nlemma dvdNeg (a : ℤ) (ha : Odd a) : ¬ (2 : ℤ) ∣ a := by rw [← even_iff_two_dvd]; exact Int.not_even_iff_odd.mpr ha\nlemma iffMprHigherOrder (P Q : Prop) (h : ¬ P ↔ Q) (hq : Q) (hp : P) : False := h.mpr hq hp\nlemma rwAddZeroNat (n m : ℕ) (h : n = m) : n + 0 = m := by rw [add_zero]; exact h\nlemma rwAddCommNat (n m : ℕ) : n + m = m + n := by rw [add_comm]\nlemma exactModCastDvd (s : ℤ) (hd : ((2 : ℕ) : ℤ) ∣ s) : (2 : ℤ) ∣ s := by exact_mod_cast hd\nlemma geom_odd (a : ℤ) (ha : Odd a) (n : ℕ) : (Odd (∑ i ∈ Finset.range n, a ^ i) ↔ Odd n) := by\n  induction n with\n  | zero => simp\n  | succ n ih =>\n    have hp : ¬ Even (a ^ n) := Int.not_even_iff_odd.mpr (ha.pow)\n    rw [Finset.sum_range_succ, Int.odd_add, ih]\n    simp [hp, Nat.odd_add_one]\nlemma val_odd (a : ℤ) (ha : Odd a) (ha2 : a ^ 2 ≠ 1) (e : ℕ) (hod : Odd e) :\n    padicValInt 2 (a ^ e - 1) = padicValInt 2 (a - 1) := by\n  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩\n  have h1 : a - 1 ≠ 0 := by\n    intro h; apply ha2; rw [sub_eq_zero.mp h]; norm_num\n  have hs : Odd (∑ i ∈ Finset.range e, a ^ i) := (geom_odd a ha e).mpr hod\n  have hs0 : (∑ i ∈ Finset.range e, a ^ i) ≠ 0 := fun h => by\n    rw [h] at hs; exact Int.not_even_iff_odd.mpr hs ⟨0, by norm_num⟩\n  have hnd : ¬ ((2 : ℕ) : ℤ) ∣ ∑ i ∈ Finset.range e, a ^ i := by\n    intro hd\n    exact Int.not_even_iff_odd.mpr hs (even_iff_two_dvd.mpr (by exact_mod_cast hd))\n  rw [← mul_geom_sum, padicValInt.mul h1 hs0, padicValInt.eq_zero_of_not_dvd hnd, add_zero]\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Tactic.NormNum\nlemma badDvd : (2 : ℤ) ∣ 3 := ⟨1, by norm_num⟩\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'lemma badExactModCast (a : ℤ) (h : ((2 : ℕ) : ℤ) = a) : (3 : ℤ) = a := by exact_mod_cast h\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 1 bash -c "printf 'import Mathlib.Algebra.Ring.Int.Parity\nlemma badRwAddZeroNat (n m : ℕ) : n + 0 = m := by rw [add_zero]\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init.Data.Fin.Basic
import Init.Data.Nat.Lemmas
theorem tDecTrue : @Decidable.rec.{1} True (fun _ => Nat) (fun _ => 0) (fun _ => 1) (Decidable.isTrue True.intro) = 1 := rfl
theorem tDecFalse : @Decidable.rec.{1} False (fun _ => Nat) (fun _ => 0) (fun _ => 1) (Decidable.isFalse (fun h => h)) = 0 := rfl
theorem tOptSome : @Option.rec.{1, 0} Nat (fun _ => Nat) 0 (fun x => x) (Option.some 7) = 7 := rfl
theorem tProdMk : @Prod.rec.{1, 0, 0} Nat Nat (fun _ => Nat) (fun a _ => a) (3, 4) = 3 := rfl
theorem tHMod : @HMod.hMod Nat Nat Nat instHMod 5 4 = 1 := rfl
theorem tFinOfNat : (Fin.ofNat 4 5).val = 1 := rfl
theorem tFinDec : (5 : Fin 4) = (1 : Fin 4) := by decide
theorem tFinAdd : ((3 : Fin 4) + (2 : Fin 4)) = (1 : Fin 4) := by decide
theorem tFinSub : (0 : Fin 4) - (1 : Fin 4) = (3 : Fin 4) := by decide
theorem tSymAdd (n : Nat) : Nat.add n 2 = Nat.succ (Nat.succ n) := rfl
theorem tSymPow (n : Nat) : Nat.pow 2 (Nat.succ n) = Nat.mul (Nat.pow 2 n) 2 := rfl
def needNZ (n : Nat) [NeZero n] : Nat := n
def tNZ1 : Nat := needNZ 1
def tNZ2 : Nat := needNZ 2
theorem tRingPow4 (n : Nat) : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
theorem tRingPow8 (n : Nat) : 2 ^ (n + 3) = 8 * 2 ^ n := by ring
theorem tRingPow4Shift (n : Nat) : 2 ^ (n + 3) = 4 * 2 ^ (n + 1) := by ring
theorem tRingPow2Shift (n : Nat) : 2 * 2 ^ (n + 1) = 2 ^ (n + 2) := by ring
theorem tRingPowBinom (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
theorem tRingOddPowStep (i k m : Nat) : (1 + 2 ^ (k + (i + 2)) * (2 * m + 1)) ^ 2 = 1 + 2 ^ (k + 1 + (i + 2)) * (2 * (m + 2 ^ (i + k) * (2 * m + 1) ^ 2) + 1) := by ring
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init.Data.Fin.Basic
theorem badFinDec : (5 : Fin 4) = (2 : Fin 4) := by decide
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init.Data.Nat.Lemmas
theorem badRingPow (n : Nat) : 2 ^ (n + 2) = 8 * 2 ^ n := by ring
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init.Data.Nat.Lemmas
theorem badRingPowShift (n : Nat) : 2 ^ (n + 3) = 8 * 2 ^ (n + 1) := by ring
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init.Data.Nat.Lemmas
theorem badRingBinom (a b : Nat) : (a + b) ^ 2 = a ^ 2 + a * b + b ^ 2 := by ring
EOF"
  run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init
theorem rintro_plain : ∀ x y : Nat, x = y → x = y := by
  rintro x y h
  exact h
theorem rintro_and (P Q : Prop) : P ∧ Q → Q ∧ P := by
  rintro ⟨hp, hq⟩
  exact ⟨hq, hp⟩
theorem rintro_exists (P : Nat → Prop) : (∃ x : Nat, P x) → ∃ y : Nat, P y := by
  rintro ⟨x, hx⟩
  exact ⟨x, hx⟩
theorem subst_eq (b b' : Bool) (h : b = b') (P : Bool → Prop) (hp : P b) : P b' := by
  subst h
  exact hp
theorem subst_rev (x : Nat) (h : 0 = x) (P : Nat → Prop) (hp : P 0) : P x := by
  subst h
  exact hp
theorem subst_mid (a b : Nat) (P : Nat → Prop) (ha : P a) (h : a = b) (hb : P b → False) : False := by
  subst h
  exact hb ha
theorem subst_after_rintro_fin (n : Nat) (g : Bool → Nat → Nat) :
    ∀ x y : Bool × Fin (2 ^ (n + 1)), g x.1 (x.2 : Nat) = g y.1 (y.2 : Nat) → x.1 = y.1 → (x.1, x.2) = (y.1, x.2) ∧ g y.1 (x.2 : Nat) = g y.1 (y.2 : Nat) := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h hb0
  have h' : g b (k : Nat) = g b' (k' : Nat) := h
  have hb : b = b' := hb0
  subst hb
  exact ⟨rfl, h'⟩
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init
theorem bad_rintro_pair : ∀ x y : Bool × Nat, x = y := by
  rintro ⟨b, k⟩ ⟨b', k'⟩
  rfl
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init
theorem bad_subst (h : Nat) : h = h := by
  subst h
  rfl
EOF"
  run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init.Data.Nat.Lemmas
import Init.Data.Int.Basic
theorem tNatCases (n : Nat) : n + 0 = n := by
  cases n with
  | zero => rfl
  | succ k => rfl
theorem tBareBoolCases (b : Bool) (h : b = true) : b = true := by
  cases b
  · exact h
  · exact h
theorem tBoolCombDep (b b' : Bool) : (if b then b' else b') = b' := by
  cases b <;> cases b'
  · rfl
  · rfl
  · rfl
  · rfl
theorem tBareApply (p q : Prop) (hpq : p → q) (hp : p) : q := by
  apply hpq
  exact hp
def tIfElseProp (b : Bool) : Int := if b then (-1 : Int) else 1
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
import Init.Data.Nat.Lemmas
theorem badNatCases (n : Nat) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k => rfl
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_STD\" ./build/tlean --stdin >/dev/null <<'EOF'
theorem badBoolComb (b b' : Bool) (h : (if b then (1 : Nat) else 1) = (if b' then 1 else 1)) : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl
EOF"
  run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null <<'EOF'
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring
namespace Task235OrderProbe
def r4 (N : ℕ) (h : 4 ∣ 2 ^ N) : (ZMod (2 ^ N))ˣ →* ZMod 4 :=
  (ZMod.castHom h (ZMod 4)).toMonoidHom.comp (Units.coeHom _)
def r8 (N : ℕ) (h : 8 ∣ 2 ^ N) : (ZMod (2 ^ N))ˣ →* ZMod 8 :=
  (ZMod.castHom h (ZMod 8)).toMonoidHom.comp (Units.coeHom _)
lemma mod_four_reduction_five (N : ℕ) (h : 4 ∣ 2 ^ N)
    (inv : ZMod (2 ^ N)) (h1 : ((5 : ℕ) : ZMod (2 ^ N)) * inv = 1) (h2 : inv * ((5 : ℕ) : ZMod (2 ^ N)) = 1) :
    r4 N h ⟨((5 : ℕ) : ZMod (2 ^ N)), inv, h1, h2⟩ = 1 := by
  show (ZMod.castHom h (ZMod 4)) ((5 : ℕ) : ZMod (2 ^ N)) = 1
  rw [map_natCast]
  decide
lemma mod_four_reduction_neg_one (N : ℕ) (h : 4 ∣ 2 ^ N) : r4 N h (-1) = -1 := by
  show (ZMod.castHom h (ZMod 4)) (((-1 : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))) = -1
  rw [Units.val_neg, Units.val_one, map_neg, map_one]
lemma mod_eight_reduction_three (N : ℕ) (h : 8 ∣ 2 ^ N)
    (inv : ZMod (2 ^ N)) (h1 : ((3 : ℕ) : ZMod (2 ^ N)) * inv = 1) (h2 : inv * ((3 : ℕ) : ZMod (2 ^ N)) = 1) :
    r8 N h ⟨((3 : ℕ) : ZMod (2 ^ N)), inv, h1, h2⟩ = 3 := by
  show (ZMod.castHom h (ZMod 8)) ((3 : ℕ) : ZMod (2 ^ N)) = 3
  rw [map_natCast]
  decide
lemma mod_eight_reduction_neg_one (N : ℕ) (h : 8 ∣ 2 ^ N) : r8 N h (-1) = -1 := by
  show (ZMod.castHom h (ZMod 8)) (((-1 : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))) = -1
  rw [Units.val_neg, Units.val_one, map_neg, map_one]
lemma neg_one_ne_one (n : ℕ) : (-1 : (ZMod (2 ^ (n + 2)))ˣ) ≠ 1 := by
  intro h
  have h4 : 4 ∣ 2 ^ (n + 2) := ⟨2 ^ n, by ring⟩
  have := congrArg (r4 (n + 2) h4) h
  rw [mod_four_reduction_neg_one, map_one] at this
  exact absurd this (by decide)
end Task235OrderProbe
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null <<'EOF'
import Mathlib.Data.ZMod.Basic
lemma badZ4Dec : ((5 : ℕ) : ZMod 4) = 2 := by decide
EOF"
  run_expect_rc 1 bash -c "LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null <<'EOF'
import Mathlib.Data.ZMod.Basic
lemma badZ4Neg : (-1 : ZMod 4) = 1 := by decide
EOF"
  run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null <<'EOF'
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Formalism.TwoAdicCyclotomicDecomposition
namespace AdmissibleUnits

def u5_236 (n : ℕ) : (ZMod (2 ^ n))ˣ := ZMod.unitOfCoprime 5 (Nat.Coprime.pow_right n (by norm_num))
def u3_237 (n : ℕ) : (ZMod (2 ^ n))ˣ := ZMod.unitOfCoprime 3 (Nat.Coprime.pow_right n (by norm_num))

def r4_236 (N : ℕ) (h : 4 ∣ 2 ^ N) : (ZMod (2 ^ N))ˣ →* ZMod 4 :=
  (ZMod.castHom h (ZMod 4)).toMonoidHom.comp (Units.coeHom _)

def r8_237 (N : ℕ) (h : 8 ∣ 2 ^ N) : (ZMod (2 ^ N))ˣ →* ZMod 8 :=
  (ZMod.castHom h (ZMod 8)).toMonoidHom.comp (Units.coeHom _)

lemma mod_four_reduction_five_236 (N : ℕ) (h : 4 ∣ 2 ^ N) : r4_236 N h (u5_236 N) = 1 := by
  unfold u5_236
  show (ZMod.castHom h (ZMod 4)) ((5 : ℕ) : ZMod (2 ^ N)) = 1
  rw [map_natCast]
  decide

lemma mod_four_reduction_neg_one_236 (N : ℕ) (h : 4 ∣ 2 ^ N) : r4_236 N h (-1) = -1 := by
  show (ZMod.castHom h (ZMod 4)) (((-1 : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))) = -1
  rw [Units.val_neg, Units.val_one, map_neg, map_one]

lemma mod_eight_reduction_three (N : ℕ) (h : 8 ∣ 2 ^ N) : r8_237 N h (u3_237 N) = 3 := by
  unfold u3_237
  show (ZMod.castHom h (ZMod 8)) ((3 : ℕ) : ZMod (2 ^ N)) = 3
  rw [map_natCast]
  decide

lemma mod_eight_reduction_neg_one (N : ℕ) (h : 8 ∣ 2 ^ N) : r8_237 N h (-1) = -1 := by
  show (ZMod.castHom h (ZMod 8)) (((-1 : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N))) = -1
  rw [Units.val_neg, Units.val_one, map_neg, map_one]

lemma mem_zpowers_nat {G : Type*} [Group G] [Finite G] {x y : G}
    (h : y ∈ Subgroup.zpowers x) : ∃ k : ℕ, x ^ k = y := by
  exact (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 h)

lemma neg_not_mem_five (n : ℕ) :
    (-1 : (ZMod (2 ^ (n + 2)))ˣ) ∉ Subgroup.zpowers (u5_236 (n + 2)) := by
  intro hm
  obtain ⟨k, hk⟩ := mem_zpowers_nat hm
  have h4 : 4 ∣ 2 ^ (n + 2) := ⟨2 ^ n, by ring⟩
  have := congrArg (r4_236 (n + 2) h4) hk
  rw [map_pow, mod_four_reduction_five_236, mod_four_reduction_neg_one_236, one_pow] at this
  exact absurd this (by decide)

lemma neg_not_mem_three (n : ℕ) :
    (-1 : (ZMod (2 ^ (n + 3)))ˣ) ∉ Subgroup.zpowers (u3_237 (n + 3)) := by
  intro hm
  obtain ⟨k, hk⟩ := mem_zpowers_nat hm
  have h8 : 8 ∣ 2 ^ (n + 3) := ⟨2 ^ n, by ring⟩
  have := congrArg (r8_237 (n + 3) h8) hk
  rw [map_pow, mod_eight_reduction_three, mod_eight_reduction_neg_one] at this
  have h9 : (3 : ZMod 8) ^ 2 = 1 := by decide
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [pow_mul, h9, one_pow] at this
    exact absurd this (by decide)
  · rw [pow_succ, pow_mul, h9, one_pow, one_mul] at this
    exact absurd this (by decide)

lemma card_units (n : ℕ) : Nat.card (ZMod (2 ^ (n + 1)))ˣ = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos n)]
  simp

lemma natCast_one_add_two_pow_mul_eq_one (N q : ℕ) : ((1 + 2 ^ N * q : ℕ) : ZMod (2 ^ N)) = 1 := by
  have h : ((2 ^ N : ℕ) : ZMod (2 ^ N)) = 0 := ZMod.natCast_self _
  rw [Nat.cast_add, Nat.cast_mul, h, zero_mul, add_zero, Nat.cast_one]

lemma natCast_one_add_two_pow_odd_ne_one (N m : ℕ) :
    ((1 + 2 ^ N * (2 * m + 1) : ℕ) : ZMod (2 ^ (N + 1))) ≠ 1 := by
  intro h
  have h' : ((1 + 2 ^ N * (2 * m + 1) : ℕ) : ZMod (2 ^ (N + 1))) = ((1 : ℕ) : ZMod (2 ^ (N + 1))) := by
    rw [h, Nat.cast_one]
  rw [ZMod.natCast_eq_natCast_iff] at h'
  have h2 := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 _)).1 h'.symm
  rw [Nat.add_sub_cancel_left, pow_succ] at h2
  have h3 := Nat.dvd_of_mul_dvd_mul_left (pow_pos two_pos N) h2
  omega

lemma unitOfCoprime_pow_eq_one_iff (N a e : ℕ) (h : Nat.Coprime a (2 ^ N)) :
    (ZMod.unitOfCoprime a h) ^ e = 1 ↔ ((a ^ e : ℕ) : ZMod (2 ^ N)) = 1 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, Nat.cast_pow]

private lemma exists_one_add_two_pow_odd_pow_two_pow_eq (i m0 : ℕ) : ∀ k : ℕ, ∃ m : ℕ,
    (1 + 2 ^ (i + 2) * (2 * m0 + 1)) ^ (2 ^ k) = 1 + 2 ^ (k + (i + 2)) * (2 * m + 1) := by
  intro k
  induction k with
  | zero => exact ⟨m0, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 2 ^ (i + k) * (2 * m + 1) ^ 2, ?_⟩
    rw [pow_succ 2 k, pow_mul, hm]
    ring

lemma orderOf_five_units_two_pow (n : ℕ) : orderOf (u5_236 (n + 2)) = 2 ^ n := by
  unfold u5_236
  cases n with
  | zero =>
    rw [pow_zero, orderOf_eq_one_iff]
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, Units.val_one]
    decide
  | succ n =>
    apply orderOf_eq_prime_pow
    · rw [unitOfCoprime_pow_eq_one_iff]
      obtain ⟨m, hm⟩ := exists_one_add_two_pow_odd_pow_two_pow_eq 0 0 n
      rw [show (5 : ℕ) = 1 + 2 ^ (0 + 2) * (2 * 0 + 1) by norm_num, hm]
      exact natCast_one_add_two_pow_odd_ne_one _ _
    · rw [unitOfCoprime_pow_eq_one_iff]
      obtain ⟨m, hm⟩ := exists_one_add_two_pow_odd_pow_two_pow_eq 0 0 (n + 1)
      rw [show (5 : ℕ) = 1 + 2 ^ (0 + 2) * (2 * 0 + 1) by norm_num, hm]
      exact natCast_one_add_two_pow_mul_eq_one _ _

lemma orderOf_three_units_two_pow (n : ℕ) : orderOf (u3_237 (n + 3)) = 2 ^ (n + 1) := by
  unfold u3_237
  apply orderOf_eq_prime_pow
  · rw [unitOfCoprime_pow_eq_one_iff]
    cases n with
    | zero => decide
    | succ n =>
      obtain ⟨m, hm⟩ := exists_one_add_two_pow_odd_pow_two_pow_eq 1 0 n
      rw [pow_succ 2 n, pow_mul' 3 (2 ^ n) 2,
        show (3 : ℕ) ^ 2 = 1 + 2 ^ (1 + 2) * (2 * 0 + 1) by norm_num, hm]
      exact natCast_one_add_two_pow_odd_ne_one _ _
  · rw [unitOfCoprime_pow_eq_one_iff]
    obtain ⟨m, hm⟩ := exists_one_add_two_pow_odd_pow_two_pow_eq 1 0 n
    rw [pow_succ 2 n, pow_mul' 3 (2 ^ n) 2,
      show (3 : ℕ) ^ 2 = 1 + 2 ^ (1 + 2) * (2 * 0 + 1) by norm_num, hm]
    exact natCast_one_add_two_pow_mul_eq_one _ _

lemma sign_eq (n : ℕ) {b b' : Bool} {k k' : ℕ}
    (h : (if b then -1 else 1) * u5_236 (n + 3) ^ k = (if b' then -1 else 1) * u5_236 (n + 3) ^ k') :
    b = b' := by
  have h4 : 4 ∣ 2 ^ (n + 3) := ⟨2 ^ (n + 1), by ring⟩
  have hr : ∀ c : Bool, r4_236 (n + 3) h4 (if c then -1 else 1) = if c then -1 else 1 := by
    intro c
    cases c
    · exact map_one _
    · exact mod_four_reduction_neg_one_236 _ _
  have := congrArg (r4_236 (n + 3) h4) h
  rw [map_mul, map_mul, hr, hr, map_pow, map_pow, mod_four_reduction_five_236, one_pow, one_pow, mul_one, mul_one] at this
  cases b <;> cases b'
  · rfl
  · exact absurd this (by decide)
  · exact absurd this (by decide)
  · rfl

lemma inj (n : ℕ) : Function.Injective (fun p : Bool × Fin (2 ^ (n + 1)) =>
    (if p.1 then -1 else 1) * u5_236 (n + 3) ^ (p.2 : ℕ)) := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h
  have h' : (if b then -1 else 1) * u5_236 (n + 3) ^ (k : ℕ) =
      (if b' then -1 else 1) * u5_236 (n + 3) ^ (k' : ℕ) := h
  have hb : b = b' := sign_eq n h'
  subst hb
  have h2 : u5_236 (n + 3) ^ (k : ℕ) = u5_236 (n + 3) ^ (k' : ℕ) := mul_left_cancel h'
  have ho : orderOf (u5_236 (n + 3)) = 2 ^ (n + 1) := orderOf_five_units_two_pow (n + 1)
  rw [pow_inj_mod, ho, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h2
  exact Prod.ext rfl (Fin.ext h2)

lemma zpowers_sq {G : Type*} [Group G] [Finite G] {g y : G} (hg : g ^ 2 = 1)
    (hy : y ∈ Subgroup.zpowers g) : y = 1 ∨ y = g := by
  obtain ⟨k, rfl⟩ := mem_zpowers_nat hy
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [pow_mul, hg, one_pow]
  · right
    rw [pow_succ, pow_mul, hg, one_pow, one_mul]

end AdmissibleUnits
end Formalism.TwoAdicCyclotomicDecomposition
EOF"
  for f in StatementU.lean ZetaNonvanishingGeneralWeights.lean ZetaNonvanishingChebyshevWeights.lean StatementFL.lean ZetaRealNonvanish.lean DefsOC.lean StatementCM.lean; do
    if [ -f "data/riemann_proof/src/Formalism/$f" ]; then
      run_expect_rc 0 bash -c "LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean \"data/riemann_proof/src/Formalism/$f\" >/dev/null"
    fi
  done
  run_expect_rc 1 bash -c "printf 'import Mathlib.Data.Complex.Basic\n#check @NonExistentMathlibSymbolXYZ\n' | LEAN_PATH=\"$RIEMANN_LP\" ./build/tlean --stdin >/dev/null"
  if [ -d data/riemann_proof/src ]; then
    run_expect_rc 0 bash -c './build/tlean --audit-project data/riemann_proof/src | grep -q "\[tlean\] project audit: OK"'
  fi
  if [ -f data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/Dirichlet.olean ]; then
    run_expect_rc 0 bash -c './build/tlean --check-olean data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/Dirichlet.olean | grep -q "\[tlean\] olean check: OK"'
  fi
  if [ -f data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean/Batteries.olean ]; then
    run_expect_rc 0 bash -c './build/tlean --check-olean data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean/Batteries.olean | grep -q "\[tlean\] olean check: OK"'
  fi
  if [ -f data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Logic.olean ]; then
    run_expect_rc 0 bash -c './build/tlean --inspect-olean data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Logic.olean | grep -q "ver=2 .*consts=34"'
    run_expect_rc 0 bash -c './build/tlean --verify-olean-kernel data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Logic.olean | grep -q "\[tlean\] olean kernel verify: OK"'
  fi
fi
run_expect_rc 1 bash -c './build/tlean --stdin < tests/negative/ill_typed_app.lean >/dev/null'
run_expect_rc 2 bash -c './build/tlean tests/positive/nonexistent.lean >/dev/null'
echo "[OK] Native ./build/tlean matched Lean 4 on 8 positive + 10 negative .lean files, --stdin, and drop-in flags (-V, --short-version, --features, -q, -D)."

echo "=== Gate 7c: Native ./build/tlean --sha256 FIPS 180-4 differential tests ==="
run_expect_rc 0 bash -c '[ "$(printf "" | ./build/tlean --sha256 -)" = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" ]'
run_expect_rc 0 bash -c '[ "$(printf "abc" | ./build/tlean --sha256 -)" = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" ]'
run_expect_rc 0 bash -c '[ "$(printf "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" | ./build/tlean --sha256 -)" = "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" ]'
run_expect_rc 0 bash -c '[ "$(./build/tlean --sha256 specs/lean/Titanium/Kernel/Level.lean)" = "$(shasum -a 256 specs/lean/Titanium/Kernel/Level.lean | awk '\''{print $1}'\'')" ]'
run_expect_rc 0 bash -c '[ "$(./build/tlean --sha256 specs/lean/Titanium/Codegen/Lower.lean)" = "$(shasum -a 256 specs/lean/Titanium/Codegen/Lower.lean | awk '\''{print $1}'\'')" ]'
run_expect_rc 2 bash -c './build/tlean --sha256 tests/positive/nonexistent.lean >/dev/null'
echo "[OK] Native ./build/tlean --sha256 matched FIPS 180-4 vectors and shasum -a 256 on spec files."

echo "=== Gate 7d: Native ./build/tlean --audit-project self-audit & negative mutation tests ==="
run_expect_rc 0 bash -c './build/tlean --audit-project specs/lean | grep -q "\[tlean\] project audit: OK"'
run_expect_rc 0 bash -c './build/tlean --audit-project tests/imports/import_main.lean | grep -q "\[tlean\] project audit: OK"'
run_expect_rc 2 bash -c './build/tlean --audit-project tests/positive/nonexistent_dir >/dev/null'
TMP_AUD=$(mktemp -d)
trap 'rm -rf "$TMP_AUD"' EXIT
cp specs/lean/Titanium.lean "$TMP_AUD/"
cp -R specs/lean/Titanium "$TMP_AUD/"
cp "$TMP_AUD/Titanium/Kernel/Level.lean" "$TMP_AUD/Level.lean.orig"
run_expect_rc 0 bash -c "\"./build/tlean\" --audit-project \"$TMP_AUD\" >/dev/null"
printf '\ndef bad := sorry\n' >> "$TMP_AUD/Titanium/Kernel/Level.lean"
run_expect_rc 1 bash -c "\"./build/tlean\" --audit-project \"$TMP_AUD\" >/dev/null"
cp "$TMP_AUD/Level.lean.orig" "$TMP_AUD/Titanium/Kernel/Level.lean"
printf '\nunsafe def bad := 0\n' >> "$TMP_AUD/Titanium/Kernel/Level.lean"
run_expect_rc 1 bash -c "\"./build/tlean\" --audit-project \"$TMP_AUD\" >/dev/null"
cp "$TMP_AUD/Level.lean.orig" "$TMP_AUD/Titanium/Kernel/Level.lean"
printf '\npartial def bad (x : Nat) : Nat := bad x\n' >> "$TMP_AUD/Titanium/Kernel/Level.lean"
run_expect_rc 1 bash -c "\"./build/tlean\" --audit-project \"$TMP_AUD\" >/dev/null"
cp "$TMP_AUD/Level.lean.orig" "$TMP_AUD/Titanium/Kernel/Level.lean"
python3 -c 'import sys; open(sys.argv[1], "ab").write(b"\n-- \xe2\x80\x94\n")' "$TMP_AUD/Titanium/Kernel/Level.lean"
run_expect_rc 1 bash -c "\"./build/tlean\" --audit-project \"$TMP_AUD\" >/dev/null"
cp "$TMP_AUD/Level.lean.orig" "$TMP_AUD/Titanium/Kernel/Level.lean"
python3 -c 'import sys; open(sys.argv[1], "ab").write(b"\n-- \x2fUsers\x2fbad\x2ffile\n")' "$TMP_AUD/Titanium/Kernel/Level.lean"
run_expect_rc 1 bash -c "\"./build/tlean\" --audit-project \"$TMP_AUD\" >/dev/null"
cp "$TMP_AUD/Level.lean.orig" "$TMP_AUD/Titanium/Kernel/Level.lean"
python3 -c 'import sys; p=sys.argv[1]; t=open(p).read(); open(p,"w").write("import Titanium.Kernel.Expr\n"+t)' "$TMP_AUD/Titanium/Kernel/Level.lean"
run_expect_rc 1 bash -c "\"./build/tlean\" --audit-project \"$TMP_AUD\" >/dev/null"
rm -rf "$TMP_AUD"
trap - EXIT
echo "[OK] Native ./build/tlean --audit-project passed clean specs and rejected sorry, unsafe, partial, em-dash, host-path, and import-cycle mutants."

echo "=== Gate 8: Self-hosted Stage 1 == Stage 2 == Stage 3 bootstrap & anti-quine check ==="
CLEAN_PATH=""
IFS=':' read -ra _PDIRS <<< "$PATH"
for _d in "${_PDIRS[@]}"; do
  [ -z "$_d" ] && continue
  case "$_d" in
    *elan*) continue ;;
  esac
  if [ -x "$_d/lean" ] || [ -x "$_d/lake" ]; then
    continue
  fi
  CLEAN_PATH="${CLEAN_PATH:+$CLEAN_PATH:}$_d"
done
if env PATH="$CLEAN_PATH" command -v lean >/dev/null 2>&1 || env PATH="$CLEAN_PATH" command -v lake >/dev/null 2>&1; then
  echo "[FAIL] CLEAN_PATH still exposes lean or lake"
  exit 1
fi
mkdir -p generated/stage2 generated/stage3
run_expect_rc 0 env PATH="$CLEAN_PATH" ./build/tlean --self-host . generated/stage2/tlean_kernel.mlir
cmp -s generated/tlean_kernel.mlir generated/stage2/tlean_kernel.mlir || {
  echo "[FAIL] Stage 2 MLIR differs from Stage 1 MLIR"
  exit 1
}
"$LLVM_BIN/mlir-opt" --verify-diagnostics generated/stage2/tlean_kernel.mlir \
  --convert-scf-to-cf --convert-cf-to-llvm --convert-arith-to-llvm \
  --finalize-memref-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts \
  -o generated/stage2/tlean_kernel.llvm.mlir
"$LLVM_BIN/mlir-translate" --mlir-to-llvmir generated/stage2/tlean_kernel.llvm.mlir -o generated/stage2/tlean_kernel.ll
"$LLVM_BIN/opt" -passes=verify generated/stage2/tlean_kernel.ll -o /dev/null
"${TLEAN_IR_CLANG:-$LLVM_BIN/clang}" -O2 -Wno-override-module -Werror -c generated/stage2/tlean_kernel.ll -o build/tlean_stage2.o
"$LLVM_BIN/clang" -Werror build/tlean_stage2.o -o build/tlean_stage2
run_expect_rc 0 env PATH="$CLEAN_PATH" ./build/tlean_stage2 --self-host . generated/stage3/tlean_kernel.mlir
cmp -s generated/tlean_kernel.mlir generated/stage3/tlean_kernel.mlir || {
  echo "[FAIL] Stage 3 MLIR differs from Stage 1 MLIR"
  exit 1
}
TMP_AQ=$(mktemp -d)
cp -R specs "$TMP_AQ/"
printf '\n-- antiquine_probe\n' >> "$TMP_AQ/specs/lean/Titanium/Kernel/Level.lean"
NEW_LVL_SHA=$(shasum -a 256 "$TMP_AQ/specs/lean/Titanium/Kernel/Level.lean" | awk '{print $1}')
run_expect_rc 0 env PATH="$CLEAN_PATH" ./build/tlean_stage2 --self-host "$TMP_AQ" "$TMP_AQ/out.mlir"
grep -q "Spec-SHA256: specs/lean/Titanium/Kernel/Level.lean $NEW_LVL_SHA" "$TMP_AQ/out.mlir" || {
  echo "[FAIL] Anti-quine check failed: mutated Level.lean SHA-256 not reflected in emitted MLIR"
  rm -rf "$TMP_AQ"
  exit 1
}
if cmp -s generated/stage2/tlean_kernel.mlir "$TMP_AQ/out.mlir"; then
  echo "[FAIL] Anti-quine check failed: mutated source produced identical MLIR"
  rm -rf "$TMP_AQ"
  exit 1
fi
# A non-string interpolation sets EH_ERR. The evaluator can still return
# the remaining text, but it must fail before opening a destination.
SH_SRC="$TMP_AQ/specs/lean/Titanium/Codegen/MLIREmitter.lean"
sed 's/{sha256Hex levelSpec}/{true}/' "$SH_SRC" > "$TMP_AQ/bad-emitter"
grep -Fq '{true}' "$TMP_AQ/bad-emitter"
mv "$TMP_AQ/bad-emitter" "$SH_SRC"
run_expect_rc 1 env PATH="$CLEAN_PATH" ./build/tlean_stage2 --self-host "$TMP_AQ" "$TMP_AQ/incomplete.mlir"
if test -e "$TMP_AQ/incomplete.mlir"; then
  echo "[FAIL] Self-host wrote a file after an evaluator error"
  rm -rf "$TMP_AQ"
  exit 1
fi
rm -rf "$TMP_AQ"
run_expect_rc 0 bash -c './build/tlean_stage2 --self-test | grep -q "\[tlean\] kernel self-test: OK"'
run_expect_rc 0 bash -c './build/tlean_stage2 --self-check | grep -q "\[tlean\] v2 self-check: OK"'
run_expect_rc 0 bash -c './build/tlean_stage2 --audit-project specs/lean | grep -q "\[tlean\] project audit: OK"'
TMP_RUN_DIR=$(mktemp -d)
TMP_RUN="$TMP_RUN_DIR/run.lean"
cat << 'EOF' > "$TMP_RUN"
def add1 (x : Nat) : Nat := x + 1
#eval add1 41
EOF
run_expect_rc 0 bash -c "[ \"\$(./build/tlean_stage2 --run \"$TMP_RUN\")\" = \"42\" ]"
rm -f "$TMP_RUN"
rmdir "$TMP_RUN_DIR"
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/kernel_typecheck.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/surface_parity.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/unicode_and_syntax.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/implicits_and_typeclasses.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/tactics_suite.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/mathlib_tactics_suite.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/mathlib_polymorphic_riemann.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/riemann_statements_elab.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/open_namespace_parity.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/pow_and_anon_ctor.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/struct_anon_and_named_inst.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/binder_diamond_inst.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/and_forall_and_infer.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/paren_proj_and_arg0.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/mvar_lctx_depth.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/prelude_proj_and_sum.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/deep_let_inst.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/proof_irrel_fast_infer.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 tests/positive/riemann_proof_kernel_check.lean >/dev/null'
run_expect_rc 0 bash -c 'printf "theorem t1 (p : Prop) (h : ¬p → False) : p := by by_contra hp; exact h hp\ntheorem t2 (p : Prop) (h : p) : ¬¬p := by push_neg; exact h\ntheorem t3 (p : Prop) (h : ¬¬p) : p := by push_neg at h; exact h\ntheorem t4 : 2 + 2 = 4 := by norm_num\ntheorem t5 (a b : Nat) : a + b = b + a := by ring\ntheorem t6 (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by linarith\n" | ./build/tlean_stage2 --stdin >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 -I tests/imports tests/imports/import_main.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/ill_typed_app.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_tactic_and_if.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_unicode_syntax.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_missing_instance.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_unify_mismatch.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_expanded_tactics.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_mathlib_tactics.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_polymorphic_ops.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_riemann_statements_elab.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_open_in_scope.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_anon_ctor.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_coefun_missing.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/negative/bad_riemann_proof.lean >/dev/null'
run_expect_rc 0 ./build/tlean_stage2 --check-export tests/export/valid_rec_iota.export
run_expect_rc 1 bash -c './build/tlean_stage2 --check-export tests/export/reject_rec_bad_ctor.export >/dev/null'
if [ -f generated/tests/riemann_env_live.export ]; then
  run_expect_rc 0 ./build/tlean_stage2 --check-export generated/tests/riemann_env_live.export
fi
run_expect_rc 1 bash -c './build/tlean_stage2 tests/imports/import_missing.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 tests/imports/import_cycle_a.lean >/dev/null'
run_expect_rc 0 bash -c './build/tlean_stage2 --check-olean specs/lean/.lake/build/lib/lean/Titanium/Kernel/Level.olean | grep -q "\[tlean\] olean check: OK"'
run_expect_rc 0 bash -c './build/tlean_stage2 --inspect-olean specs/lean/.lake/build/lib/lean/Titanium/Kernel/Level.olean | grep -q "ver=4 .*consts=125 ax=0 def=104 thm=14 ind=1 ctor=5 rec=1"'
run_expect_rc 0 bash -c './build/tlean_stage2 --verify-olean-kernel specs/lean/.lake/build/lib/lean/Titanium/Kernel/Level.olean | grep -q "\[tlean\] olean kernel verify: OK"'
run_expect_rc 1 bash -c './build/tlean_stage2 --check-olean tests/positive/kernel_typecheck.lean >/dev/null'
run_expect_rc 1 bash -c './build/tlean_stage2 --inspect-olean tests/positive/kernel_typecheck.lean >/dev/null'
run_expect_rc 2 bash -c './build/tlean_stage2 --verify-olean-kernel tests/positive/nonexistent.olean >/dev/null'
TMP_OL2=$(mktemp -d)
printf 'import Titanium.Kernel.Level\ndef useLevel (l : Titanium.Kernel.Level) : Titanium.Kernel.Level := l\n' > "$TMP_OL2/use_olean.lean"
run_expect_rc 0 ./build/tlean_stage2 -I specs/lean/.lake/build/lib/lean "$TMP_OL2/use_olean.lean"
printf 'import Titanium.Kernel.Level\ndef badLevel (l : Titanium.Kernel.Level) : Nat := l\n' > "$TMP_OL2/bad_olean_type.lean"
run_expect_rc 1 bash -c "./build/tlean_stage2 -I specs/lean/.lake/build/lib/lean \"$TMP_OL2/bad_olean_type.lean\" >/dev/null"
rm -rf "$TMP_OL2"
if [ -f data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean ]; then
  run_expect_rc 0 bash -c './build/tlean_stage2 --check-olean data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean | grep -q "\[tlean\] olean check: OK"'
  run_expect_rc 0 bash -c './build/tlean_stage2 --inspect-olean data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean | grep -q "ver=2 .*consts=39"'
  run_expect_rc 0 bash -c './build/tlean_stage2 --verify-olean-kernel data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/RiemannZeta.olean | grep -q "\[tlean\] olean kernel verify: OK"'
  run_expect_rc 0 bash -c './build/tlean_stage2 --verify-olean-kernel data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/DirichletContinuation.olean | grep -q "\[tlean\] olean kernel verify: OK"'
  run_expect_rc 0 bash -c 'printf "import Mathlib.Init\n" | ./build/tlean_stage2 -I data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean -I data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean --stdin >/dev/null'
  run_expect_rc 0 bash -c 'LEAN_PATH=data/riemann_proof/.lake/packages/mathlib/.lake/build/lib/lean:data/riemann_proof/.lake/packages/batteries/.lake/build/lib/lean ./build/tlean_stage2 --stdin <<< "import Mathlib.Init" >/dev/null'
fi
echo "[OK] Stage 1 == Stage 2 == Stage 3 bit-for-bit parity (no lean/lake in PATH), anti-quine mutation check, and Stage 2 execution tests passed."

bash tests/cli_ndjson.sh tlean tlean_stage2

echo "=== ALL SDD GATES PASSED ==="
