#!/usr/bin/env bash
# Differential tests on fresh official Lean exports. Never supply an empty
# export as a positive fixture, even if the exporter returns success.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
toolchain=$(cd "$repo/specs/lean" && lean --print-prefix)
export LEAN_SYSROOT="$toolchain" PATH="$toolchain/bin:$PATH" LEAN_PATH=.
scratch=$(mktemp -d)
trap 'rm -f "$scratch"/*; rmdir "$scratch"' EXIT
cd "$scratch"
cp "$repo/tests/ndjson/Or38.ndjson" Or38.ndjson

cat > Elementary.lean <<'LEAN'
universe u v w
def maxWord : Nat := 18446744073709551615
def aboveWord : Nat := 18446744073709551616
theorem sameBig : (18446744073709551616 : Nat) = 18446744073709551616 := rfl
theorem manyDigits : (123456789012345678901234567890123456789012345678901234567890 : Nat) =
    123456789012345678901234567890123456789012345678901234567890 := rfl
def regroup (_A : Sort u) (_B : Sort v) (_C : Sort w) (α : Sort (max (max u v) w)) : Sort (max u (max v w)) := α
def regroupSucc (_A : Sort u) (_B : Sort v) (_C : Sort w) (α : Sort (max (max (u+1) (v+2)) (w+1))) : Sort (max (v+2) (max (u+1) (w+1))) := α
theorem throwRefl (A : Type u) (m : Type v → Type w) (h : {α : Type v} → A → m α) : HEq (@h) (@h) := HEq.refl _
theorem catchRefl (A : Type u) (m : Type v → Type w) (h : {α : Type v} → m α → (A → m α) → m α) : HEq (@h) (@h) := HEq.refl _
inductive OtherEq (α : Sort u) (a : α) : Prop → Prop where
  | refl : OtherEq α a True
def idU (α : Sort u) (x : α) : α := x
def withLet (P : Prop) : Prop := let Q := P; Q
opaque sealed (P : Prop) (h : P) : P := h
theorem keep (P : Prop) (p : P) : P := p
theorem keep₂ (P : Prop) (p : P) : P := keep P p
theorem boolId (b : Bool) : b = b := rfl
theorem swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := ⟨h.right, h.left⟩
theorem either (P Q : Prop) (p : P) : P ∨ Q := Or.inl p
def inc (n : Nat) : Nat := n + 1
theorem two : 1 + 1 = 2 := rfl
LEAN
lean -DwarningAsError=true -o Elementary.olean Elementary.lean
for n in idU withLet sealed keep keep₂ boolId swap either inc two regroup regroupSucc throwRefl catchRefl \
    maxWord aboveWord sameBig manyDigits; do
  leanexport Elementary -- "$n" > "$n.ndjson"
  grep -q "\"str\":\"$n\"" "$n.ndjson"
  grep -Eq '^\{"(thm|def|opaque)"' "$n.ndjson"
done
leanexport Init.Prelude -- eq_of_heq > eq_of_heq.ndjson
grep -q '"str":"eq_of_heq"' eq_of_heq.ndjson
grep -q '^{"thm":' eq_of_heq.ndjson
leanexport Init.Prelude -- MonadExceptOf.noConfusionType > noConfusion.ndjson
grep -q '"str":"noConfusionType"' noConfusion.ndjson
grep -q '^{"def":' noConfusion.ndjson
leanexport Elementary -- OtherEq > OtherEq.ndjson
grep -q '"str":"OtherEq"' OtherEq.ndjson
grep -q '^{"inductive":' OtherEq.ndjson
printf 'theorem falseId (P Q : Prop) (p : P) : Q := p\n' > Wrong.lean
if lean -DwarningAsError=true Wrong.lean > wrong.log 2>&1; then
  echo "Official Lean accepted the invalid statement" >&2
  exit 1
fi
grep -qi 'type mismatch' wrong.log
printf 'theorem falseSum : 1 + 1 = 3 := rfl\n' > WrongSum.lean
if lean -DwarningAsError=true WrongSum.lean > wrong_sum.log 2>&1; then
  echo "Official Lean accepted a wrong sum" >&2
  exit 1
fi
grep -qi 'error:' wrong_sum.log
printf 'theorem falseBig : (18446744073709551616 : Nat) = 18446744073709551617 := rfl\n' > WrongBig.lean
if lean -DwarningAsError=true WrongBig.lean > wrong_big.log 2>&1; then
  echo "Official Lean accepted distinct natural literals as equal" >&2
  exit 1
fi
grep -qi 'error:' wrong_big.log

# These are mutations of test data, never an alternative checker.
python3 - <<'PY'
import copy
import json
from pathlib import Path

def rows(name):
    return [json.loads(row) for row in Path(name + ".ndjson").read_text().splitlines()]

def dump(name, data, **options):
    Path(name + ".ndjson").write_text("\n".join(json.dumps(r, **options) for r in data))

# The same number of fields, parameters and indices does not suffice to
# register equality. OtherEq's index is Prop instead of the parameter type.
x = rows("OtherEq")
assert not any(row.get("str", {}).get("str") == "Eq" for row in x)
root = next(row["str"] for row in x if row.get("str", {}).get("str") == "OtherEq")
assert root["pre"] == 0
root["str"] = "Eq"
dump("wrong_equality", x)
# Removing a summand on either side must fail conversion, including when
# the remaining side is bounded by the complete maximum.
for index in (1, 3):
    x = rows("regroup")
    maxima = [r for r in x if "max" in r]
    assert len(maxima) == 4
    assert maxima[1]["max"][0] == maxima[0]["il"]
    assert maxima[3]["max"][1] == maxima[2]["il"]
    maxima[index]["max"] = maxima[0]["max"]
    dump("missing_summand" + str(index), x)
# Give the right side of a numeral equality its own literal and OfNat
# applications. Keep the exported proof and the left side unchanged.
def second_literal(value):
    data = rows("sameBig")
    decl = data.pop()
    terms = {r["ie"]: r for r in data if "ie" in r}
    literal, = [r["ie"] for r in data if "natVal" in r]
    eq = terms[decl["thm"]["type"]]["app"]
    rhs = eq["arg"]
    assert terms[eq["fn"]]["app"]["arg"] == rhs
    fresh = len(terms)
    data.append({"ie": fresh, "natVal": value})
    changed = {literal: fresh}
    for idx in range(literal + 1, rhs + 1):
        if "app" not in terms[idx]:
            continue
        app = terms[idx]["app"]
        if any(ref in changed for ref in app.values()):
            fresh += 1
            changed[idx] = fresh
            data.append({"ie": fresh, "app": {k: changed.get(v, v) for k, v in app.items()}})
    data.append({"ie": fresh + 1, "app": {"fn": eq["fn"], "arg": changed[rhs]}})
    decl["thm"]["type"] = fresh + 1
    return data + [decl]

dump("repeat_big", second_literal(str(1 << 64)))
dump("different_big", second_literal(str((1 << 64) + 1)))
dump("low_word", second_literal("0"))
dump("twice_big", second_literal(str(1 << 65)))
for name, value in (("digit_limit", "9" * 4096), ("too_many_digits", "9" * 4097),
                    ("bad_decimal", "9" * 30 + "x"), ("extra_zero", "0" + "9" * 25)):
    x = rows("sameBig")
    next(row for row in x if "natVal" in row)["natVal"] = value
    dump(name, x)
modern = rows("Or38")
assert modern[0]["meta"]["format"]["version"] == "3.2.0"
group = next(r["inductive"] for r in modern if "inductive" in r)
assert not group["types"][0]["hasLargeElim"]
assert group["recs"][0]["rules"] == [] and group["recs"][0]["numMinors"] == 2
group["recs"][0]["numMinors"] = 0
dump("missing_minors", modern)
group["recs"][0]["numMinors"] = 2
group["types"][0]["hasLargeElim"] = True
dump("missing_rules", modern)
p = rows("keep")
assert p[0]["meta"]["format"]["version"] == "3.1.0"
assert p[-1]["thm"]["value"] != 0 and {"ie": 0, "sort": 0} in p
dump("ordered", p, sort_keys=True, ensure_ascii=True)
dump("reversed", [dict(reversed(list(row.items()))) for row in p])
dump("unicode", rows("keep₂"), ensure_ascii=True)
x = copy.deepcopy(p)
x[1]["str"]["str"] = 'ok"\\\t\n😀'
dump("escapes", x)
for version in ("3.0.0", "3.2.0", "9.9.9"):
    x = copy.deepcopy(p)
    x[0]["meta"]["format"]["version"] = version
    dump("version" + version, x)
x = copy.deepcopy(p)
new_id = sum("ie" in row for row in p)
x.insert(-1, {"ie": new_id, "mdata": {"expr": x[-1]["thm"]["value"], "data": {}}})
x[-1]["thm"]["value"] = new_id
dump("metadata", x)
x[-2]["mdata"]["expr"] = new_id
dump("self_metadata", x)
for k, v in (("value", 0), ("type", 0), ("all", []), ("name", 0)):
    x = copy.deepcopy(p)
    x[-1]["thm"][k] = v
    dump("bad_" + k, x)
x = copy.deepcopy(p)
x[-1]["thm"]["value"] = new_id
dump("forward", x)
x = copy.deepcopy(p)
x[1]["in"] += 1
dump("gap", x)
x = copy.deepcopy(p)
x[-1]["thm"]["extra"] = True
dump("extra", x)
x = rows("idU")
params = x[-1]["def"]["levelParams"]
assert len(params) == 1
x[-1]["def"]["levelParams"] = []
dump("free_universe", x)
x[-1]["def"]["levelParams"] = params * 2
dump("repeated_universe", x)
x = rows("idU")
d = x[-1].pop("def")
d.pop("hints")
d.pop("safety")
x[-1]["thm"] = d
dump("nonprop", x)
x = rows("two")
values = [r for r in x if r.get("natVal") == "2"]
assert len(values) == 1
values[0]["natVal"] = "3"
dump("wrong_sum", x)
x = rows("sealed")
x[-1]["opaque"]["isUnsafe"] = True
dump("unsafe_opaque", x)
x = rows("boolId")
first = next(r["inductive"] for r in x if "inductive" in r)
first["ctors"][0]["numFields"] += 1
dump("wrong_field_count", x)
first["ctors"][0]["numFields"] -= 1
first["recs"][0]["rules"][0]["nfields"] += 1
dump("wrong_rule_count", x)
first["recs"][0]["rules"][0]["nfields"] -= 1
first["recs"][0]["rules"][0]["rhs"] = 0
dump("wrong_rule_body", x)
x = rows("boolId")
for row in x:
    if "inductive" not in row:
        continue
    block = row["inductive"]
    t = block["types"][0]
    t.pop("isReflexive")
    t.update(hasEta=False, hasLargeElim=True, hasProjections=False,
             isImpredicative=False, isK=block["recs"][0]["k"])
dump("old_header", x)
x[0]["meta"]["format"]["version"] = "3.2.0"
dump("modern", x)
block["types"][0]["isK"] = not block["recs"][0]["k"]
dump("bad_k", x)
dump("header_only", p[:1])
dump("no_decl", p[:-1])
dump("no_header", p[1:])
dump("second_header", p + p[:1])
dump("unknown", p + [{"unknown": 1}])
dump("late_error", p + [{"ie": new_id, "bvar": -1}])
dump("sticky", p[:1] + [{"unknown": 1}] + p[1:])
dump("untrusted", p[:-1] + [{"axiom": {"name": 1, "type": 4,
     "isUnsafe": False, "levelParams": []}}])
raw = Path("keep.ndjson").read_bytes()
# The opening brace is consumed by format detection before the first block.
for size in (65536, 65537, 65538, 131073):
    body = raw.rstrip()
    Path(f"block{size}.ndjson").write_bytes(
        body[:1] + b" " * (size - len(body)) + body[1:])
encoded = raw.replace(b'"keep"', '"δelta"'.encode(), 1)
first = encoded.index('δ'.encode())
split = encoded[:1] + b" " * (65536 - first) + encoded[1:]
assert split[65536:65538] == 'δ'.encode()
Path("split_char.ndjson").write_bytes(split)
Path("split_bad.ndjson").write_bytes(split[:65537] + b"!" + split[65538:])
Path("block_bad.ndjson").write_bytes(Path("block65537.ndjson").read_bytes() + b"\n{")
# Same bucket (42923) for two different decoded components at the root.
fresh = max(row.get("in", 0) for row in p) + 1
colliding = [{"in": fresh + i, "str": {"pre": 0, "str": component}}
             for i, component in enumerate(("tag1140", "tag4004", "tag1140"))]
dump("shared_bucket", p + colliding[:2])
dump("bucket_repeat", p + colliding)
Path("crlf.ndjson").write_bytes(b" \t" + raw.replace(b"\n", b"\r\n"))
Path("duplicate.ndjson").write_bytes(raw.replace(b'"ie":0', b'"ie":0,"\\u0069e":0', 1))
Path("overflow.ndjson").write_bytes(raw.replace(b'"ie":0', b'"ie":18446744073709551616', 1))
Path("leading_zero.ndjson").write_bytes(raw.replace(b'"ie":0', b'"ie":00', 1))
Path("surrogate.ndjson").write_bytes(raw.replace(b'"keep"', b'"\\ud800"', 1))
Path("bad_utf8.ndjson").write_bytes(raw.replace(b'"keep"', b'"\xc0\x80"', 1))
Path("truncated.ndjson").write_bytes(raw.rstrip()[:-1])
Path("nul.ndjson").write_bytes(raw + b'\0')
Path("overlong.ndjson").write_bytes(raw + b'{' + b' ' * 1048576 + b'}')
Path("deep.ndjson").write_bytes(raw + b'{"ie":7,"bvar":' + b'[' * 65 + b']' * 65 + b'}')
PY

expect() {
  local expected=$1 name=$2 rc=0
  "$checker" --check-export "$name.ndjson" > result.log 2>&1 || rc=$?
  if [[ $rc != "$expected" ]]; then
    echo "$checker $name file returned $rc, expected $expected" >&2
    cat result.log >&2
    exit 1
  fi
  rc=0
  "$checker" --check-export - < "$name.ndjson" > result.log 2>&1 || rc=$?
  if [[ $rc != "$expected" ]]; then
    echo "$checker $name stdin returned $rc, expected $expected" >&2
    cat result.log >&2
    exit 1
  fi
}

for stage in "$@"; do
  checker="$repo/build/$stage"
  "$checker" --features | grep -q "export-ndjson"
  "$checker" --help | grep -q "Lean NDJSON"
  for name in idU withLet sealed keep keep₂ boolId swap either inc two regroup regroupSucc throwRefl catchRefl \
      maxWord aboveWord sameBig manyDigits \
      OtherEq eq_of_heq noConfusion repeat_big digit_limit \
      ordered reversed unicode escapes version3.0.0 version3.2.0 metadata modern Or38 crlf \
      block65536 block65537 block65538 block131073 split_char shared_bucket; do
    expect 0 "$name"
  done
  for name in version9.9.9 self_metadata bad_value bad_type bad_all bad_name forward \
      gap extra nonprop free_universe repeated_universe wrong_field_count \
      different_big twice_big low_word too_many_digits bad_decimal extra_zero \
      wrong_equality missing_summand1 missing_summand3 \
      wrong_rule_count wrong_rule_body wrong_sum unsafe_opaque old_header missing_minors missing_rules bad_k header_only no_decl no_header \
      second_header unknown late_error sticky untrusted duplicate overflow leading_zero \
      surrogate bad_utf8 truncated nul overlong deep block_bad split_bad bucket_repeat; do
    expect 1 "$name"
  done
  expect 1 bad_value
  line=$(awk 'END { print NR }' bad_value.ndjson)
  grep -Fqx "[tlean] NDJSON line $line" result.log
  expect 1 header_only
  grep -Fqx "[tlean] NDJSON contains no checked declaration" result.log
  for legacy in valid_recursive_nat reject_wrong_ind_result reject_non_positive_ind; do
    expected=1
    if [[ $legacy == valid_* ]]; then expected=0; fi
    rc=0
    "$checker" --check-export "$repo/tests/export/$legacy.export" > result.log 2>&1 || rc=$?
    test "$rc" -eq "$expected"
  done
  echo "[OK] $stage NDJSON exports and negative controls passed through file and stdin"
done
test "$#" -gt 0
