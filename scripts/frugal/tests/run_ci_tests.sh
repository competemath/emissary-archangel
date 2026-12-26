#!/usr/bin/env bash
# Equivalence and Lake-integration tests for the frugal bounded-memory Lean front end.
# Runs on Linux CI against Lean v4.33.0 (flt-anthropic), v4.34.0-rc2 (tengoku), v4.37.1, and v4.38.0-rc2 (evolution):
#   1. Tactic-script cut cases (scripts/frugal/tests/cases/*.lean): exit/diagnostic parity, Inspect.lean, axiom parity, leanchecker, per-case EXPECT assertions.
#   2. Term-scope & lazy-bracket cases (scripts/frugal/tests/term_cases/*.lean): scopes + lazy modes, diagnostic/#eval parity, Inspect.lean, axiom parity, leanchecker, per-case EXPECT assertions.
#   3. Rolling-parts + driver.py pruned-window cases: RollDump.lean declaration/type/value/extension parity + planner/fallback/clash assertions.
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

LEANCHECKER_EXPORT_ONLY=0
_lc_help=$("$LEAN_BIN/leanchecker" --help 2>&1 || true)
case "$_lc_help" in
  *--from-export*) LEANCHECKER_EXPORT_ONLY=1 ;;
esac

run_leanchecker() {
  local mod=$1
  if [ "$LEANCHECKER_EXPORT_ONLY" -eq 1 ]; then
    "$LEAN_BIN/lean" --run "$TESTS/ReplayCheck.lean" "$mod"
  else
    "$LEAN_BIN/leanchecker" "$mod"
  fi
}

check_leanchecker() {
  local ol=$1 mod=$2
  local td rc=0
  td=$(mktemp -d "$WORK/lc.XXXXXX")
  mkdir -p "$td/lib"
  cp "$ol" "$td/lib/${mod}.olean"
  (cd "$td" && LEAN_PATH="$td/lib" run_leanchecker "$mod" > /dev/null 2>&1) || rc=$?
  rm -rf "$td"
  return "$rc"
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

fail_case() {
  echo "FAIL $1"
  bad=$((bad + 1))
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
  expect_fail=0
  case "$c" in
    15_real_error|21_prune_ambiguous) expect_fail=1 ;;
  esac

  set +e
  (cd "$d" && FRUGAL_CUT_STEPS=0 "$FR" Case.lean -o ref.olean --module Case > ref.log 2>&1)
  ref_rc=$?
  # shellcheck disable=SC2086
  (cd "$d" && run_until_done cut.log env FRUGAL_CUT_STEPS=3 FRUGAL_CUT_MIN_REST=1 FRUGAL_CUT_LOG=1 $extra "$FR" Case.lean -o cut.olean --module Case)
  cut_rc=$?
  set -e

  if [ "$ref_rc" -ne "$cut_rc" ]; then
    fail_case "[cases/$c]: exit code $cut_rc != ref $ref_rc"
    continue
  fi
  if [ "$expect_fail" -eq 1 ]; then
    if [ "$ref_rc" -eq 0 ]; then
      fail_case "[cases/$c]: expected non-zero exit code, got 0"
      continue
    fi
    if ! diff -u <(grep -v '^frugal:' "$d/ref.log") <(grep -v '^frugal:' "$d/cut.log") > /dev/null; then
      fail_case "[cases/$c]: compiler diagnostics differ"
      diff -u <(grep -v '^frugal:' "$d/ref.log") <(grep -v '^frugal:' "$d/cut.log") || true
      continue
    fi
    if [ "$c" = "15_real_error" ]; then
      if ! grep -q 'piece wrong\._cut_0 failed' "$d/cut.log" || ! grep -q 'compiling wrong again without cuts' "$d/cut.log"; then
        fail_case "[cases/$c]: missing piece-failure retry without cuts in cut.log"
        cat "$d/cut.log"
        continue
      fi
    fi
    echo "  ok cases/$c (expected fail rc=$cut_rc)"
    continue
  fi

  if [ "$ref_rc" -ne 0 ] || [ ! -f "$d/ref.olean" ] || [ ! -f "$d/cut.olean" ]; then
    fail_case "[cases/$c]: expected rc=0 and both ref.olean + cut.olean (rc=$cut_rc)"
    cat "$d/cut.log" || true
    continue
  fi

  decls=$(grep -m1 '^-- CHECK:' "$f" | cut -c11- || true)
  set +e
  # shellcheck disable=SC2086
  "$LEAN_BIN/lean" --run "$TESTS/Inspect.lean" "$d/cut.olean" "$d/ref.olean" $decls > "$d/inspect.log" 2>&1
  ins_rc=$?
  set -e
  if [[ " $extra " == *" FRUGAL_CUT_DEFS=1 "* ]]; then
    if ! grep -q 'pieces: [1-9][0-9]*, of which theorems [1-9][0-9]*, axioms 0$' "$d/inspect.log" || grep -q 'type identical: false' "$d/inspect.log"; then
      fail_case "[cases/$c]: FRUGAL_CUT_DEFS=1 did not emit theorem cut pieces or broke declaration types"
      cat "$d/inspect.log"
      continue
    fi
  elif [ "$ins_rc" -ne 0 ]; then
    fail_case "[cases/$c]: Inspect.lean reported mismatch"
    cat "$d/inspect.log"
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
    fail_case "[cases/$c]: axioms differ"
    diff -u "$d/ref.check.ax" <(grep -F -f "$d/ref.prefixes" "$d/cut.ax") || true
    continue
  fi
  if ! check_leanchecker "$d/cut.olean" Case; then
    fail_case "[cases/$c]: leanchecker rejected cut.olean"
    continue
  fi

  case_ok=1
  case "$c" in
    01_assumption)
      grep -q 'piece imp1\._cut_0 failed' "$d/cut.log" && grep -q 'compiling imp1 again without cuts' "$d/cut.log" || case_ok=0 ;;
    02_simp_star)
      grep -q 'piece imp2\._cut_0 failed' "$d/cut.log" && grep -q 'compiling imp2 again without cuts' "$d/cut.log" || case_ok=0 ;;
    03_omega_context)
      grep -q 'piece imp3\._cut_0 failed' "$d/cut.log" && grep -q 'compiling imp3 again without cuts' "$d/cut.log" || case_ok=0 ;;
    04_bullets_cases_seq)
      ! grep -q 'compiling .* again without cuts' "$d/cut.log" \
        && grep -q 'pieces: 3,' "$d/inspect.log" \
        && grep -q '^br: theorem; type identical: true; value identical: false$' "$d/inspect.log" \
        && grep -q '^cs: theorem; type identical: true; value identical: false$' "$d/inspect.log" || case_ok=0 ;;
    08_namespace_open_options)
      ! grep -q 'compiling .* again without cuts' "$d/cut.log" \
        && grep -q 'pieces: 3,' "$d/inspect.log" \
        && grep -q '^Bar\.usesOpen: theorem; type identical: true; value identical: false$' "$d/inspect.log" \
        && grep -q '^Bar\.inNs: theorem; type identical: true; value identical: false$' "$d/inspect.log" \
        && grep -q '^usesScoped: theorem; type identical: true; value identical: false$' "$d/inspect.log" || case_ok=0 ;;
    09_local_attribute)
      grep -q 'piece usesLocalSimp\._cut_0 failed' "$d/cut.log" && grep -q 'compiling usesLocalSimp again without cuts' "$d/cut.log" || case_ok=0 ;;
    10_private)
      ! grep -q 'compiling .* again without cuts' "$d/cut.log" \
        && grep -q 'pieces: 2,' "$d/inspect.log" \
        && grep -q '_private\.Case\.0\.priv' "$d/inspect.log" \
        && grep -q '^usesPriv: theorem; type identical: true; value identical: false$' "$d/inspect.log" || case_ok=0 ;;
    12_two_cut_decls)
      ! grep -q 'compiling .* again without cuts' "$d/cut.log" \
        && grep -q 'pieces: 2,' "$d/inspect.log" \
        && grep -q '^first: theorem; type identical: true; value identical: false$' "$d/inspect.log" \
        && grep -q '^second: theorem; type identical: true; value identical: false$' "$d/inspect.log" || case_ok=0 ;;
    14_example_and_goals_with_unknowns)
      [ "$(grep -c '^frugal: cut ' "$d/cut.log")" -eq 1 ] \
        && grep -Eq '^frugal: cut ex\._cut_0 before step [7-9] ' "$d/cut.log" \
        && grep -q 'pieces: 1,' "$d/inspect.log" \
        && grep -q '^ex: theorem; type identical: true; value identical: false$' "$d/inspect.log" || case_ok=0 ;;
    16_def_proof_field_cut)
      grep -q '^dataDef: def; type identical: true; value identical: true$' "$d/inspect.log" \
        && grep -q '^withProof: def; type identical: true; value identical: false$' "$d/inspect.log" || case_ok=0 ;;
    17_where_helper)
      grep -q 'piece outer\._cut_1 failed' "$d/cut.log" && grep -q 'compiling outer again without cuts' "$d/cut.log" || case_ok=0 ;;
  esac
  if [ "$case_ok" -ne 1 ]; then
    fail_case "[cases/$c]: case-specific EXPECT assertion failed"
    cat "$d/cut.log" "$d/inspect.log" || true
    continue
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
  decls=$(grep -m1 '^-- CHECK:' "$f" | cut -c11- || true)
  expect_fail=0
  [ "$c" = "10_errors" ] && expect_fail=1

  set +e
  # shellcheck disable=SC2086
  (cd "$d" && run_until_done ref.log env FRUGAL_TERM_BYTES=0 FRUGAL_LAZY_BYTES=0 FRUGAL_CUT_STEPS=0 $extra "$FR" Case.lean -o ref.olean --module Case)
  ref_rc=$?
  set -e

  if [ "$expect_fail" -eq 1 ] && [ "$ref_rc" -eq 0 ]; then
    fail_case "[term_cases/$c]: expected ref failure, got 0"
    continue
  fi
  if [ "$expect_fail" -eq 0 ] && { [ "$ref_rc" -ne 0 ] || [ ! -f "$d/ref.olean" ]; }; then
    fail_case "[term_cases/$c]: ref compile failed (rc=$ref_rc)"
    cat "$d/ref.log" || true
    continue
  fi
  [ -f "$d/ref.olean" ] && dump_axioms "$d/ref.olean" Case "$d/ref.ax"

  mode_failed=0
  for mode in scopes lazy; do
    if [ "$mode" = "scopes" ]; then
      lb=0
    else
      lb=30
    fi
    set +e
    # shellcheck disable=SC2086
    (cd "$d" && run_until_done "$mode.log" env FRUGAL_TERM_BYTES=30 FRUGAL_LAZY_BYTES="$lb" $extra "$FR" Case.lean -o "$mode.olean" --module Case)
    mode_rc=$?
    set -e

    if [ "$ref_rc" -ne "$mode_rc" ]; then
      fail_case "[term_cases/$c/$mode]: exit code $mode_rc != ref $ref_rc"
      mode_failed=1
      continue
    fi
    if ! diff -u <(grep -v '^frugal:' "$d/ref.log") <(grep -v '^frugal:' "$d/$mode.log") > /dev/null; then
      fail_case "[term_cases/$c/$mode]: compiler/eval messages differ from stock"
      diff -u <(grep -v '^frugal:' "$d/ref.log") <(grep -v '^frugal:' "$d/$mode.log") || true
      mode_failed=1
      continue
    fi
    if [ "$expect_fail" -eq 1 ]; then
      continue
    fi
    if [ ! -f "$d/$mode.olean" ]; then
      fail_case "[term_cases/$c/$mode]: missing $mode.olean despite rc=0"
      mode_failed=1
      continue
    fi
    # shellcheck disable=SC2086
    if ! "$LEAN_BIN/lean" --run "$TESTS/Inspect.lean" "$d/$mode.olean" "$d/ref.olean" $decls > "$d/$mode.inspect.log" 2>&1; then
      fail_case "[term_cases/$c/$mode]: Inspect.lean reported mismatch"
      cat "$d/$mode.inspect.log"
      mode_failed=1
      continue
    fi
    dump_axioms "$d/$mode.olean" Case "$d/$mode.ax"
    sed 's/: \[.*//; s/$/: [/' "$d/ref.ax" > "$d/ref.prefixes"
    if ! diff -u "$d/ref.ax" <(grep -F -f "$d/ref.prefixes" "$d/$mode.ax") > /dev/null; then
      fail_case "[term_cases/$c/$mode]: axioms differ"
      mode_failed=1
      continue
    fi
    if ! check_leanchecker "$d/$mode.olean" Case; then
      fail_case "[term_cases/$c/$mode]: leanchecker rejected $mode.olean"
      mode_failed=1
      continue
    fi

    case "$c" in
      01_unknown_expected_type)
        ex1_terms=$(grep -c '^ex1\._term_' "$d/$mode.ax" || true)
        ex2_terms=$(grep -c '^ex2\._term_' "$d/$mode.ax" || true)
        if [ "$ex1_terms" -lt 1 ] || [ "$ex1_terms" -gt 2 ] || [ "$ex2_terms" -lt $((ex1_terms * 2)) ] \
          || ! grep -q '^ex2: theorem; type identical: true; value identical: false$' "$d/$mode.inspect.log"; then
          fail_case "[term_cases/$c/$mode]: unknown-expected-type guard assertion failed"
          cat "$d/$mode.inspect.log"
          mode_failed=1
        fi ;;
      04_large_term_in_def)
        if ! grep -q '^53$' "$d/$mode.log" || ! grep -q '0 auxiliary theorems' "$d/$mode.log"; then
          fail_case "[term_cases/$c/$mode]: expected #eval 53 and 0 auxiliary theorems"
          cat "$d/$mode.log"
          mode_failed=1
        fi ;;
      08_by_blocks_and_script_cut)
        if ! grep -q '2 pieces done' "$d/$mode.log" \
          || ! grep -q '^bb1: theorem; type identical: true; value identical: false$' "$d/$mode.inspect.log" \
          || ! grep -q '^bb2: theorem; type identical: true; value identical: false$' "$d/$mode.inspect.log"; then
          fail_case "[term_cases/$c/$mode]: nested tactic script cut assertion failed"
          cat "$d/$mode.log" "$d/$mode.inspect.log"
          mode_failed=1
        fi ;;
      09_big_statement_small_proof_and_reverse)
        if [ "$mode" = "scopes" ]; then
          if ! grep -Eq '[1-9][0-9]* term scopes \([1-9][0-9]* auxiliary theorems' "$d/scopes.log" \
            || ! grep -q '^bs1: theorem; type identical: true; value identical: true$' "$d/scopes.inspect.log" \
            || ! grep -q '^bs2: theorem; type identical: true; value identical: false$' "$d/scopes.inspect.log"; then
            fail_case "[term_cases/$c/scopes]: expected statement splicing + proof auxiliary theorems"
            cat "$d/scopes.log" "$d/scopes.inspect.log"
            mode_failed=1
          fi
        fi ;;
    esac
  done

  if [ "$c" = "09_big_statement_small_proof_and_reverse" ] && [ "$mode_failed" -eq 0 ]; then
    set +e
    (cd "$d" && run_until_done stmt.log env FRUGAL_TERM_BYTES=30 FRUGAL_STMT_BYTES=30 "$FR" Case.lean -o stmt.olean --module Case)
    stmt_rc=$?
    set -e
    if [ "$stmt_rc" -ne 0 ] || [ ! -f "$d/stmt.olean" ] || ! grep -Eq '[1-9][0-9]* statement pieces' "$d/stmt.log" || ! check_leanchecker "$d/stmt.olean" Case; then
      fail_case "[term_cases/$c/stmt]: FRUGAL_STMT_BYTES=30 did not emit kernel-valid _stmt_ pieces"
      cat "$d/stmt.log" || true
      mode_failed=1
    fi
  fi

  [ "$mode_failed" -eq 0 ] && echo "  ok term_cases/$c (rc=$ref_rc)"
done

echo "=== Suite 3: Rolling-parts + driver.py pruned-window equivalence ==="
mkdir -p "$WORK/roll"
for f in "$TESTS"/cases/*.lean; do
  c=$(basename "$f" .lean)
  d="$WORK/roll/$c"
  mkdir -p "$d/ref" "$d/roll"
  cp "$f" "$d/Case.lean"
  extra=$(grep -m1 '^-- ENV:' "$f" | cut -c9- || true)
  expect_fail=0
  case "$c" in
    15_real_error|21_prune_ambiguous) expect_fail=1 ;;
  esac

  set +e
  # shellcheck disable=SC2086
  (cd "$d/ref" && env FRUGAL_CUT_STEPS=3 FRUGAL_CUT_MIN_REST=1 $extra "$FR" ../Case.lean -o Case.olean --module Case > log 2>&1)
  ref_rc=$?
  drv_args=$(python3 -c 'import json, sys; print(json.dumps(sys.argv[1:]))' ../Case.lean -o Case.olean --module Case)
  # shellcheck disable=SC2086
  (cd "$d/roll" && env FRUGAL_CUT_STEPS=3 FRUGAL_CUT_MIN_REST=1 $extra FRUGAL_ROLL=1 FRUGAL_PRUNE=1 FRUGAL_WINDOW=3 FRUGAL_MAX_COMMANDS=2 FRUGAL_MAX_PIECES=1 FRUGAL_STATE=st FRUGAL_PROCS_LOG=procs.jsonl FRUGAL_MAX_PROCS=400 FRUGAL_DRIVER_BIN="$FR" FRUGAL_DRIVER_ARGS="$drv_args" python3 "$DRIVER" > log 2>&1)
  roll_rc=$?
  set -e

  if [ "$ref_rc" -ne "$roll_rc" ]; then
    fail_case "[roll/$c]: exit code $roll_rc != ref $ref_rc"
    continue
  fi
  if [ "$expect_fail" -eq 1 ]; then
    if [ "$roll_rc" -eq 0 ]; then
      fail_case "[roll/$c]: expected non-zero exit code, got 0"
      continue
    fi
    if [ "$c" = "21_prune_ambiguous" ]; then
      if ! grep -qi 'ambiguous' "$d/roll/log" || ! grep -q 'A\.foo' "$d/roll/log" || ! grep -Eq '"parts": [2-9]' "$d/roll/procs.jsonl"; then
        fail_case "[roll/$c]: expected both _root_.foo and A.foo parts loaded and ambiguity diagnostic"
        cat "$d/roll/log" "$d/roll/procs.jsonl" || true
        continue
      fi
    fi
    echo "  ok roll/$c (expected fail rc=$roll_rc)"
    continue
  fi

  if [ "$ref_rc" -ne 0 ] || [ ! -f "$d/ref/Case.olean" ] || [ ! -f "$d/roll/Case.olean" ]; then
    fail_case "[roll/$c]: expected rc=0 and both Case.olean files (rc=$roll_rc)"
    cat "$d/roll/log" || true
    continue
  fi

  "$LEAN_BIN/lean" --run "$TESTS/RollDump.lean" "$d/ref" Case > "$d/ref.dump" 2>&1
  "$LEAN_BIN/lean" --run "$TESTS/RollDump.lean" "$d/roll" Case > "$d/roll.dump" 2>&1
  if [ ! -s "$d/ref.dump" ] || grep -q 'error' "$d/ref.dump" "$d/roll.dump"; then
    fail_case "[roll/$c]: RollDump.lean failed"
    cat "$d/ref.dump" "$d/roll.dump"
    continue
  fi
  if ! diff -u "$d/ref.dump" "$d/roll.dump"; then
    fail_case "[roll/$c]: RollDump constants or extension entries differ"
    continue
  fi

  roll_ok=1
  case "$c" in
    18_local_toplevel)
      [ -f "$d/roll/Case/_frugal/p000001.olean" ] \
        && [ ! -f "$d/roll/Case/_frugal/p000002.olean" ] \
        && grep -q "no place to end a part at the window's end" "$d/roll/log" || roll_ok=0 ;;
    20_prune_autobound)
      ! grep -qE '"(fallback|whole)"' "$d/roll/procs.jsonl" \
        && grep -q '"parts": 0,' "$d/roll/procs.jsonl" \
        && grep -Eq '"parts": [1-4],' "$d/roll/procs.jsonl" || roll_ok=0 ;;
    22_prune_global_state)
      ! grep -qE '"(fallback|whole)"' "$d/roll/procs.jsonl" \
        && grep -q '"parts":' "$d/roll/procs.jsonl" || roll_ok=0 ;;
    24_prune_quot_clash)
      grep -Eq '"clashes": [1-9]' "$d/roll/procs.jsonl" || roll_ok=0 ;;
  esac
  if [ "$roll_ok" -ne 1 ]; then
    fail_case "[roll/$c]: prune/rolling behavior assertion failed"
    cat "$d/roll/log" "$d/roll/procs.jsonl" || true
    continue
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
python3 - "$PROJ" "$FR" <<'JOBPY'
import json, os, sys
proj, fr = sys.argv[1], sys.argv[2]
os.makedirs(os.path.join(proj, ".lake", "build"), exist_ok=True)
with open(os.path.join(proj, ".lake", "build", "emissary-frugal-job.json"), "w", encoding="utf-8") as h:
    json.dump({"frugal_bin": fr, "module": "Lib.B", "olean": ".lake/build/lib/lean/Lib/B.olean", "src_file": "Lib/B.lean"}, h)
JOBPY
(cd "$PROJ" && FRUGAL_PLAIN_BYTES=0 FRUGAL_MAX_COMMANDS=1 python3 "$LAKE_MOD")
if [ -e "$PROJ/.lake/build/emissary-frugal-job.json" ]; then
  fail_case "[lake-int]: leftover emissary-frugal-job.json found"
fi

sha_a_after=$(sha256sum "$PROJ/.lake/build/lib/lean/Lib/A.olean" | cut -d' ' -f1)
if [ "$sha_a_before" != "$sha_a_after" ]; then
  fail_case "[lake-int]: Lib.A was rebuilt during frugal build of Lib.B"
fi
if [ ! -f "$PROJ/.lake/build/lib/lean/Lib/B.olean" ] || [ ! -f "$PROJ/.lake/build/lib/lean/Lib/B/_frugal/p000001.olean" ]; then
  fail_case "[lake-int]: expected Lib/B.olean and rolling part Lib/B/_frugal/p000001.olean"
  ls -la "$PROJ/.lake/build/lib/lean/Lib" "$PROJ/.lake/build/lib/lean/Lib/B/_frugal" || true
fi
if compgen -G "$PROJ/.lake/build/lib/lean/Lib/B.olean.state*" > /dev/null; then
  fail_case "[lake-int]: leftover .state scratch files found"
fi

sha_b_before=$(sha256sum "$PROJ/.lake/build/lib/lean/Lib/B.olean" | cut -d' ' -f1)
(cd "$PROJ" && "$LEAN_BIN/lake" build Lib.C)
sha_b_after=$(sha256sum "$PROJ/.lake/build/lib/lean/Lib/B.olean" | cut -d' ' -f1)
if [ "$sha_b_before" != "$sha_b_after" ]; then
  fail_case "[lake-int]: stock lake build Lib.C rebuilt frugal-compiled Lib.B"
fi
if [ "$LEANCHECKER_EXPORT_ONLY" -eq 1 ]; then
  (cd "$PROJ" && "$LEAN_BIN/lake" env "$LEAN_BIN/lean" --run "$TESTS/ReplayCheck.lean" Lib.C)
else
  (cd "$PROJ" && "$LEAN_BIN/lake" env "$LEAN_BIN/leanchecker" Lib.C)
fi

closure_out=$(cd "$PROJ" && "$LEAN_BIN/lake" env "$LEAN_BIN/lean" --run "$ROOT/scripts/corpus-closure-batch.lean" Lib Lib.B Lib.C)
if ! printf '%s\n' "$closure_out" | grep -q $'^Lib\\.b1\tLib\\.B\t'; then
  fail_case "[lake-int]: corpus-closure-batch.lean did not attribute rolling-part constant Lib.b1 to Lib.B"
  echo "$closure_out"
fi
if printf '%s\n' "$closure_out" | grep -q '_frugal'; then
  fail_case "[lake-int]: corpus-closure-batch.lean leaked _frugal part module name"
  echo "$closure_out"
fi
echo "  ok lake-int (stock -> frugal rolling parts -> stock + leanchecker + corpus-closure-batch)"

echo "=== Suite 5: Multi-link snapshot resume + dropTheoremSnapshots ABI parity ==="
SNAP="$WORK/snap-abi"
mkdir -p "$SNAP"
python3 - "$SNAP/Many.lean" <<'PY'
import sys
lines = [
    "namespace SnapAbi",
    "def baseVal (n : Nat) : Nat := match n with | 0 => 1 | k + 1 => baseVal k + 2",
    "structure Box where x : Nat",
    "def mkBox (n : Nat) : Box := ⟨baseVal n⟩",
]
for i in range(40):
    lines.append(f"theorem thm_{i} (n : Nat) : baseVal n + {i} = {i} + baseVal n := Nat.add_comm _ _")
lines += [
    "theorem finalThm : (mkBox 2).x = 5 := rfl",
    "end SnapAbi",
]
open(sys.argv[1], "w").write("\n".join(lines) + "\n")
PY
cat > "$SNAP/Downstream.lean" <<'EOF'
import Many
theorem checkDefEq : SnapAbi.baseVal 3 = 7 := by
  simp [SnapAbi.baseVal]
theorem checkFinal : (SnapAbi.mkBox 2).x = 5 := SnapAbi.finalThm
EOF
set +e
(cd "$SNAP" && FRUGAL_CUT_STEPS=0 FRUGAL_KEEP_SNAPSHOTS=1 "$FR" Many.lean -o ref.olean --module Many > ref.log 2>&1)
s5_ref=$?
(cd "$SNAP" && run_until_done drop.log env FRUGAL_CUT_STEPS=0 FRUGAL_KEEP_SNAPSHOTS=0 FRUGAL_MAX_COMMANDS=12 "$FR" Many.lean -o Many.olean --module Many)
s5_drop=$?
set -e
if [ "$s5_ref" -ne 0 ] || [ "$s5_drop" -ne 0 ] || [ ! -f "$SNAP/ref.olean" ] || [ ! -f "$SNAP/Many.olean" ]; then
  fail_case "[snap-abi]: multi-link resume + dropTheoremSnapshots failed (ref=$s5_ref drop=$s5_drop)"
  cat "$SNAP/drop.log" || true
else
  if ! grep -q 'carried on from link 2' "$SNAP/drop.log"; then
    fail_case "[snap-abi]: expected multi-link CompactedRegion resume (link >= 2) in drop.log"
    cat "$SNAP/drop.log" || true
  elif ! "$LEAN_BIN/lean" --run "$TESTS/Inspect.lean" "$SNAP/Many.olean" "$SNAP/ref.olean" SnapAbi.baseVal SnapAbi.mkBox SnapAbi.thm_0 SnapAbi.thm_39 SnapAbi.finalThm > "$SNAP/inspect.log" 2>&1; then
    fail_case "[snap-abi]: Inspect.lean mismatch between kept vs dropped theorem snapshots"
    cat "$SNAP/inspect.log" || true
  elif ! check_leanchecker "$SNAP/Many.olean" Many; then
    fail_case "[snap-abi]: leanchecker rejected Many.olean"
  elif ! (cd "$SNAP" && LEAN_PATH="$SNAP" "$LEAN_BIN/lean" Downstream.lean -o Downstream.olean > downstream.log 2>&1); then
    fail_case "[snap-abi]: downstream realization of SnapAbi.baseVal failed after dropTheoremSnapshots"
    cat "$SNAP/downstream.log" || true
  elif ! (cd "$SNAP" && LEAN_PATH="$SNAP" run_leanchecker Downstream); then
    fail_case "[snap-abi]: leanchecker rejected Downstream.olean"
  else
    echo "  ok snap-abi (multi-link CompactedRegion save/load + dropTheoremSnapshots + downstream def realization)"
  fi
fi

if [ "$LEANCHECKER_EXPORT_ONLY" -eq 1 ]; then
  NEG="$WORK/replay-neg"
  mkdir -p "$NEG"
  "$LEAN_BIN/lean" --run /dev/stdin "$NEG/Bad.olean" <<'NEGEOF'
import Lean
open Lean
def main (args : List String) : IO Unit := do
  let [out] := args | throw <| IO.userError "need out path"
  let badConst := ConstantInfo.thmInfo {
    name := `bad_false
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
    all := [`bad_false]
  }
  let md : ModuleData := {
    isModule := false
    imports := #[{ module := `Init }]
    constNames := #[`bad_false]
    constants := #[badConst]
    extraConstNames := #[]
    entries := #[]
  }
  saveModuleDataParts `Bad #[(System.FilePath.mk out, md)]
NEGEOF
  if check_leanchecker "$NEG/Bad.olean" Bad; then
    fail_case "[replay-neg]: check_leanchecker accepted unsound Bad.olean"
  else
    echo "  ok replay-neg (check_leanchecker + ReplayCheck.lean rejected unsound Bad.olean)"
  fi
fi

if [ "$bad" -ne 0 ]; then
  echo "FAILED: $bad failure(s) on $TC"
  exit 1
fi
echo "ALL FRUGAL CI SUITES PASSED on $TC"
