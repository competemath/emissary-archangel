#!/usr/bin/env bash
# Equivalence and Lake-integration tests for the frugal bounded-memory Lean front end.
# Runs on Linux CI against Lean v4.33.0 (flt-anthropic) and v4.34.0-rc2 (tengoku):
#   1. Tactic-script cut cases (scripts/frugal/tests/cases/*.lean): exit parity, Inspect.lean, axiom parity, leanchecker.
#   2. Term-scope & lazy-bracket cases (scripts/frugal/tests/term_cases/*.lean): exit parity, Inspect.lean, axiom parity, leanchecker.
#   3. Rolling-parts + driver.py pruned-window cases: RollDump.lean declaration/type/value parity.
#   4. Lake trace & corpus-closure integration: stock Lib.A -> frugal rolling-part Lib.B -> stock Lib.C (no rebuilds) + logicalModule attribution.
set -euo pipefail

TC=${1:-leanprover/lean4:v4.34.0-rc2}
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
TESTS="$ROOT/scripts/frugal/tests"
DRIVER="$ROOT/scripts/frugal/driver.py"
LAKE_MOD="$ROOT/scripts/frugal/lake_module.py"
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

echo "=== Building frugal on $TC ==="
bash "$ROOT/scripts/build-frugal.sh" "$TC" "$WORK/frugal"
FR="$WORK/frugal/.lake/build/bin/frugal"
SYSROOT=$(cd "$WORK/frugal" && lean --print-prefix | tail -n 1 | tr -d '\r')
export LEAN_SYSROOT="$SYSROOT"
export PATH="$SYSROOT/bin:$PATH"
LEAN_BIN="$SYSROOT/bin"

dump_axioms() {
  local ol=$1 mod=$2 out=$3
  local td
  td=$(mktemp -d "$WORK/ax.XXXXXX")
  mkdir -p "$td/lib"
  cp "$ol" "$td/lib/${mod}.olean"
  cat > "$td/Ax.lean" <<EOF
import $mod
import Lean
open Lean Elab Command in
run_cmd do
  let env <- getEnv
  let some idx := env.getModuleIdx? \`$mod | throwError "module not found"
  let names := env.header.moduleData[idx.toNat]!.constNames.qsort (fun a b => a.toString < b.toString)
  for n in names do
    IO.println s!"{n}: {(<- collectAxioms n).toList}"
EOF
  (cd "$td" && LEAN_PATH="$td/lib" "$LEAN_BIN/lean" Ax.lean > "$out" 2>&1)
  rm -rf "$td"
}

check_leanchecker() {
  local ol=$1 mod=$2
  local td
  td=$(mktemp -d "$WORK/lc.XXXXXX")
  mkdir -p "$td/lib"
  cp "$ol" "$td/lib/${mod}.olean"
  (cd "$td" && LEAN_PATH="$td/lib" "$LEAN_BIN/leanchecker" "$mod" > /dev/null 2>&1)
  rm -rf "$td"
}

run_until_done() {
  local out_log=$1; shift
  local rc=75 tries=0
  while [ "$rc" -eq 75 ]; do
    tries=$((tries + 1))
    if [ "$tries" -gt 400 ]; then
      echo "exceeded 400 frugal pauses" >> "$out_log"
      return 3
    fi
    set +e
    "$@" >> "$out_log" 2>&1
    rc=$?
    set -e
  done
  return "$rc"
}

bad=0

echo "=== Suite 1: Tactic-script cut equivalence (cases/*.lean) ==="
mkdir -p "$WORK/cases"
for f in "$TESTS"/cases/*.lean; do
  c=$(basename "$f" .lean)
  d="$WORK/cases/$c"
  mkdir -p "$d"
  cp "$f" "$d/Case.lean"
  extra=$(grep -m1 '^-- ENV:' "$f" | cut -c9- || true)

  set +e
  (cd "$d" && FRUGAL_CUT_STEPS=0 "$FR" Case.lean -o ref.olean --module Case > ref.log 2>&1)
  ref_rc=$?
  # shellcheck disable=SC2086
  (cd "$d" && run_until_done cut.log env FRUGAL_CUT_STEPS=3 FRUGAL_CUT_MIN_REST=1 $extra "$FR" Case.lean -o cut.olean --module Case)
  cut_rc=$?
  set -e

  if [ "$ref_rc" -ne "$cut_rc" ]; then
    echo "FAIL [cases/$c]: exit code $cut_rc != ref $ref_rc"
    bad=$((bad + 1))
    continue
  fi
  if [ -f "$d/ref.olean" ] && [ -f "$d/cut.olean" ]; then
    decls=$(grep -m1 '^-- CHECK:' "$f" | cut -c11- || true)
    set +e
    # shellcheck disable=SC2086
    "$LEAN_BIN/lean" --run "$TESTS/Inspect.lean" "$d/cut.olean" "$d/ref.olean" $decls > "$d/inspect.log" 2>&1
    ins_rc=$?
    set -e
    if [[ " $extra " == *" FRUGAL_CUT_DEFS=1 "* ]]; then
      # FRUGAL_CUT_DEFS=1 (opt-in, off in production) intentionally cuts proof fields inside definitions,
      # changing the proof subterm of the def while preserving every CHECK declaration's type, 0 cut axioms, and kernel validity.
      if ! grep -q 'axioms 0$' "$d/inspect.log" || grep -q 'type identical: false' "$d/inspect.log"; then
        echo "FAIL [cases/$c]: FRUGAL_CUT_DEFS=1 broke declaration types or left cut axioms"
        cat "$d/inspect.log"
        bad=$((bad + 1))
        continue
      fi
    elif [ "$ins_rc" -ne 0 ]; then
      echo "FAIL [cases/$c]: Inspect.lean reported mismatch"
      cat "$d/inspect.log"
      bad=$((bad + 1))
      continue
    fi
    dump_axioms "$d/ref.olean" Case "$d/ref.ax"
    dump_axioms "$d/cut.olean" Case "$d/cut.ax"
    if [[ " $extra " == *" FRUGAL_CUT_DEFS=1 "* ]]; then
      grep -v '\._proof_' "$d/ref.ax" > "$d/ref.check.ax"
    else
      cp "$d/ref.ax" "$d/ref.check.ax"
    fi
    sed 's/: \[.*//; s/$/: [/' "$d/ref.check.ax" > "$d/ref.prefixes"
    if ! diff -u "$d/ref.check.ax" <(grep -F -f "$d/ref.prefixes" "$d/cut.ax") > /dev/null; then
      echo "FAIL [cases/$c]: axioms differ"
      diff -u "$d/ref.check.ax" <(grep -F -f "$d/ref.prefixes" "$d/cut.ax") || true
      bad=$((bad + 1))
      continue
    fi
    if ! check_leanchecker "$d/cut.olean" Case; then
      echo "FAIL [cases/$c]: leanchecker rejected cut.olean"
      bad=$((bad + 1))
      continue
    fi
  fi
  echo "  ok cases/$c (rc=$cut_rc)"
done

echo "=== Suite 2: Term-scope & lazy-bracket equivalence (term_cases/*.lean) ==="
mkdir -p "$WORK/term_cases"
for f in "$TESTS"/term_cases/*.lean; do
  c=$(basename "$f" .lean)
  d="$WORK/term_cases/$c"
  mkdir -p "$d"
  cp "$f" "$d/Case.lean"
  extra=$(grep -m1 '^-- ENV:' "$f" | cut -c9- || true)

  set +e
  # shellcheck disable=SC2086
  (cd "$d" && run_until_done ref.log env FRUGAL_TERM_BYTES=0 FRUGAL_LAZY_BYTES=0 FRUGAL_CUT_STEPS=0 $extra "$FR" Case.lean -o ref.olean --module Case)
  ref_rc=$?
  # shellcheck disable=SC2086
  (cd "$d" && run_until_done lazy.log env FRUGAL_TERM_BYTES=30 FRUGAL_LAZY_BYTES=30 $extra "$FR" Case.lean -o lazy.olean --module Case)
  lazy_rc=$?
  set -e

  if [ "$ref_rc" -ne "$lazy_rc" ]; then
    echo "FAIL [term_cases/$c]: exit code $lazy_rc != ref $ref_rc"
    bad=$((bad + 1))
    continue
  fi
  if [ -f "$d/ref.olean" ] && [ -f "$d/lazy.olean" ]; then
    if ! "$LEAN_BIN/lean" --run "$TESTS/Inspect.lean" "$d/lazy.olean" "$d/ref.olean" > "$d/inspect.log" 2>&1; then
      echo "FAIL [term_cases/$c]: Inspect.lean reported mismatch"
      cat "$d/inspect.log"
      bad=$((bad + 1))
      continue
    fi
    dump_axioms "$d/ref.olean" Case "$d/ref.ax"
    dump_axioms "$d/lazy.olean" Case "$d/lazy.ax"
    sed 's/: \[.*//; s/$/: [/' "$d/ref.ax" > "$d/ref.prefixes"
    if ! diff -u "$d/ref.ax" <(grep -F -f "$d/ref.prefixes" "$d/lazy.ax") > /dev/null; then
      echo "FAIL [term_cases/$c]: axioms differ"
      bad=$((bad + 1))
      continue
    fi
    if ! check_leanchecker "$d/lazy.olean" Case; then
      echo "FAIL [term_cases/$c]: leanchecker rejected lazy.olean"
      bad=$((bad + 1))
      continue
    fi
  fi
  echo "  ok term_cases/$c (rc=$lazy_rc)"
done

echo "=== Suite 3: Rolling-parts + driver.py pruned-window equivalence ==="
mkdir -p "$WORK/roll"
for f in "$TESTS"/cases/*.lean; do
  c=$(basename "$f" .lean)
  d="$WORK/roll/$c"
  mkdir -p "$d/ref" "$d/roll"
  cp "$f" "$d/Case.lean"
  extra=$(grep -m1 '^-- ENV:' "$f" | cut -c9- || true)

  set +e
  # shellcheck disable=SC2086
  (cd "$d/ref" && env FRUGAL_CUT_STEPS=3 FRUGAL_CUT_MIN_REST=1 $extra "$FR" ../Case.lean -o Case.olean --module Case > log 2>&1)
  ref_rc=$?
  # shellcheck disable=SC2086
  (cd "$d/roll" && env FRUGAL_CUT_STEPS=3 FRUGAL_CUT_MIN_REST=1 $extra FRUGAL_ROLL=1 FRUGAL_PRUNE=1 FRUGAL_WINDOW=3 FRUGAL_MAX_COMMANDS=2 FRUGAL_MAX_PIECES=1 FRUGAL_STATE=st FRUGAL_MAX_PROCS=400 python3 "$DRIVER" "$FR" ../Case.lean -o Case.olean --module Case > log 2>&1)
  roll_rc=$?
  set -e

  if [ "$ref_rc" -ne "$roll_rc" ]; then
    echo "FAIL [roll/$c]: exit code $roll_rc != ref $ref_rc"
    bad=$((bad + 1))
    continue
  fi
  if [ -f "$d/ref/Case.olean" ] && [ -f "$d/roll/Case.olean" ]; then
    "$LEAN_BIN/lean" --run "$TESTS/RollDump.lean" "$d/ref" Case 2>&1 | grep -v '^entries' > "$d/ref.dump"
    "$LEAN_BIN/lean" --run "$TESTS/RollDump.lean" "$d/roll" Case 2>&1 | grep -v '^entries' > "$d/roll.dump"
    if [ ! -s "$d/ref.dump" ] || grep -q 'error' "$d/ref.dump" "$d/roll.dump"; then
      echo "FAIL [roll/$c]: RollDump.lean failed"
      cat "$d/ref.dump" "$d/roll.dump"
      bad=$((bad + 1))
      continue
    fi
    if ! diff -u "$d/ref.dump" "$d/roll.dump"; then
      echo "FAIL [roll/$c]: RollDump constants differ"
      bad=$((bad + 1))
      continue
    fi
  fi
  echo "  ok roll/$c (rc=$roll_rc)"
done

echo "=== Suite 4: Lake trace & corpus-closure integration ==="
PROJ="$WORK/lake-proj"
mkdir -p "$PROJ/Lib"
printf '%s\n' "$TC" > "$PROJ/lean-toolchain"
cat > "$PROJ/lakefile.toml" <<'EOF'
name = "frugal_int"
defaultTargets = ["Lib"]

[[lean_lib]]
name = "Lib"
EOF
cat > "$PROJ/Lib/A.lean" <<'EOF'
namespace Lib
def aVal : Nat := 40
end Lib
EOF
cat > "$PROJ/Lib/B.lean" <<'EOF'
import Lib.A
namespace Lib
def b1 : Nat := aVal + 1
def b2 : Nat := b1 + 1
theorem bThm : b2 = 42 := rfl
end Lib
EOF
cat > "$PROJ/Lib/C.lean" <<'EOF'
import Lib.B
namespace Lib
theorem cThm : b2 = 42 := bThm
end Lib
EOF

(cd "$PROJ" && "$LEAN_BIN/lake" build Lib.A)
sha_a_before=$(sha256sum "$PROJ/.lake/build/lib/lean/Lib/A.olean" | cut -d' ' -f1)

# Force rolling parts on Lib.B (1 command per process, plain rolling enabled even on tiny file)
FRUGAL_PLAIN_BYTES=0 FRUGAL_MAX_COMMANDS=1 python3 "$LAKE_MOD" "$FR" "$PROJ" Lib.B "$PROJ/.lake/build/lib/lean/Lib/B.olean" --src-file "Lib/B.lean"

sha_a_after=$(sha256sum "$PROJ/.lake/build/lib/lean/Lib/A.olean" | cut -d' ' -f1)
if [ "$sha_a_before" != "$sha_a_after" ]; then
  echo "FAIL [lake-int]: Lib.A was rebuilt during frugal build of Lib.B"
  bad=$((bad + 1))
fi
if [ ! -f "$PROJ/.lake/build/lib/lean/Lib/B.olean" ] || [ ! -f "$PROJ/.lake/build/lib/lean/Lib/B/_frugal/p000001.olean" ]; then
  echo "FAIL [lake-int]: expected Lib/B.olean and rolling part Lib/B/_frugal/p000001.olean"
  ls -la "$PROJ/.lake/build/lib/lean/Lib" "$PROJ/.lake/build/lib/lean/Lib/B/_frugal" || true
  bad=$((bad + 1))
fi
if compgen -G "$PROJ/.lake/build/lib/lean/Lib/B.olean.state*" > /dev/null; then
  echo "FAIL [lake-int]: leftover .state scratch files found"
  bad=$((bad + 1))
fi

sha_b_before=$(sha256sum "$PROJ/.lake/build/lib/lean/Lib/B.olean" | cut -d' ' -f1)
(cd "$PROJ" && "$LEAN_BIN/lake" build Lib.C)
sha_b_after=$(sha256sum "$PROJ/.lake/build/lib/lean/Lib/B.olean" | cut -d' ' -f1)
if [ "$sha_b_before" != "$sha_b_after" ]; then
  echo "FAIL [lake-int]: stock lake build Lib.C rebuilt frugal-compiled Lib.B"
  bad=$((bad + 1))
fi
(cd "$PROJ" && "$LEAN_BIN/lake" env "$LEAN_BIN/leanchecker" Lib.C)

closure_out=$(cd "$PROJ" && "$LEAN_BIN/lake" env "$LEAN_BIN/lean" --run "$ROOT/scripts/corpus-closure-batch.lean" Lib Lib.B Lib.C)
if ! printf '%s\n' "$closure_out" | grep -q $'^Lib\\.b1\tLib\\.B\t'; then
  echo "FAIL [lake-int]: corpus-closure-batch.lean did not attribute rolling-part constant Lib.b1 to Lib.B"
  echo "$closure_out"
  bad=$((bad + 1))
fi
if printf '%s\n' "$closure_out" | grep -q '_frugal'; then
  echo "FAIL [lake-int]: corpus-closure-batch.lean leaked _frugal part module name"
  echo "$closure_out"
  bad=$((bad + 1))
fi
echo "  ok lake-int (stock -> frugal rolling parts -> stock + leanchecker + corpus-closure-batch)"

if [ "$bad" -ne 0 ]; then
  echo "FAILED: $bad failure(s) on $TC"
  exit 1
fi
echo "ALL FRUGAL CI SUITES PASSED on $TC"
