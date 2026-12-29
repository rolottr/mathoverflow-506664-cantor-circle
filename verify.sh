#!/usr/bin/env bash
# End-to-end verification of this repository from a clean clone (Lean 4 v4.37.0, Mathlib v4.37.0).
#   1. textual statement checks against the vendored upstream Formal Conjectures file
#   2. Lean build (zero errors; the only warning is the single target `sorry` in Challenge.lean)
#   3. Challenge.lean elaborates with exactly one `sorry` and no other warnings
#   4. Lean gate: source scan, build, pinned packages, leanchecker kernel replay, out-of-band axiom audit
#   5. Registry comparator on Challenge / Solution (`lake comparator --config comparator.json`)
# Second-kernel replay (con-ron, nanoda) is run separately via `bash scripts/second_kernel.sh`.
# Ends with `VERIFY_OK`, or exits non-zero with `VERIFY_FAILED`.
set -euo pipefail

cd "$(dirname "$0")"

fail() { echo "verify.sh: $*" >&2; echo "VERIFY_FAILED"; exit 1; }
trap 'echo "VERIFY_FAILED"' ERR

command -v lake >/dev/null 2>&1 || fail "lake not found (install elan: https://lean-lang.org/install/)"
PY="$(command -v python3 || true)"
[ -n "$PY" ] || fail "python3 not found"
export PYTHONDONTWRITEBYTECODE=1
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

echo "== 1. Statement identity against vendored upstream Formal Conjectures file"
"$PY" -B scripts/verify_statements.py

echo "== 2. Lean toolchain and Mathlib build"
if [ ! -d .lake/packages/mathlib/.lake/build ]; then
  echo "Mathlib cache not present: running lake exe cache get"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi
[ "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.0" ] || fail "lean-toolchain is not v4.37.0"
[ "$(cat .lake/packages/mathlib/lean-toolchain)" = "$(cat lean-toolchain)" ] || fail "Mathlib toolchain differs from lean-toolchain"

SORRY_RE='^warning: Challenge\.lean:[0-9]+:[0-9]+: declaration uses `sorry`$'
echo "building (lake build, LEAN_NUM_THREADS=$LEAN_NUM_THREADS)"
BUILD_LOG="$(lake build 2>&1)" || { echo "$BUILD_LOG"; fail "lake build failed"; }
echo "$BUILD_LOG" | grep -vE "$SORRY_RE" || true
n_expected="$("$PY" -B -c 'import json; print(len(json.load(open("comparator.json"))["theorem_names"]))')"
n_sorry="$(echo "$BUILD_LOG" | grep -cE "$SORRY_RE" || true)"
UNEXPECTED="$(echo "$BUILD_LOG" | grep -E "(^|[^A-Za-z])(error|warning):" | grep -vE "$SORRY_RE" || true)"
if [ -n "$UNEXPECTED" ]; then
  echo "$UNEXPECTED"; fail "lake build reported unexpected errors or warnings"
fi
[ "$n_sorry" -eq "$n_expected" ] || fail "expected $n_expected sorry warning from Challenge.lean, found $n_sorry"
echo "PASS: lake build with $n_expected target sorry in Challenge.lean and zero other warnings"

echo "== 3. Challenge.lean standalone elaboration"
tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT
lake env lean Challenge.lean > "$tmpdir/challenge.log" 2>&1 || { cat "$tmpdir/challenge.log"; fail "Challenge.lean did not elaborate"; }
cat "$tmpdir/challenge.log"
n_sorry="$(grep -cE "declaration uses .sorry." "$tmpdir/challenge.log" || true)"
[ "$n_sorry" -eq "$n_expected" ] || fail "expected $n_expected sorry warning in Challenge.lean, found $n_sorry"
if grep -E "error|warning" "$tmpdir/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  cat "$tmpdir/challenge.log"; fail "unexpected diagnostics in Challenge.lean"
fi
echo "PASS: Challenge.lean elaborates cleanly with $n_expected target sorry"

echo "== 4. Lean gate: source scan, pinned packages, leanchecker kernel replay, out-of-band axiom audit"
"$PY" -B scripts/lean_gate.py --root "$PWD" --module MO506664 --module Solution \
  --theorem Mathoverflow506664.mathoverflow_506664 | tee "$tmpdir/gate.log"
grep -qx "RESULT: PASS" "$tmpdir/gate.log" || fail "Lean gate did not print RESULT: PASS"

echo "== 5. Comparator on Challenge and Solution"
lake comparator --config comparator.json | tee "$tmpdir/comparator.log"
grep -q "Your solution is okay" "$tmpdir/comparator.log" || fail "comparator did not accept the solution"

trap - ERR
echo "VERIFY_OK"
