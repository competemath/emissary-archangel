#!/bin/bash
# Build per-module olean-export for one toolchain, cached separately from stock
# infra/lean4export/<toolchain>/ so the two patched binaries never collide.
#   scripts/build-olean-export.sh [toolchain] [dest]
#     default leanprover/lean4:v4.34.0-rc2, infra/olean-export
set -euo pipefail
TC=${1:-leanprover/lean4:v4.34.0-rc2}
ROOT=$(cd "$(dirname "$0")/.." && pwd)
DEST=${2:-$ROOT/infra/olean-export}
if ! [[ "$TC" =~ ^(leanprover/lean4:)?v([0-9]+)\.([0-9]+)\.[0-9]+(-rc[0-9]+)?$ ]]; then
  echo "olean-export requires a release or -rc Lean >= v4.15 toolchain (got $TC)"; exit 2
fi
major=${BASH_REMATCH[2]}; minor=${BASH_REMATCH[3]}
if ! { [ "$major" -gt 4 ] || { [ "$major" -eq 4 ] && [ "$minor" -ge 15 ]; }; }; then
  echo "olean-export requires Lean >= v4.15 (got $TC)"; exit 2
fi
[ -d "$DEST/.git" ] || git clone -q https://github.com/leanprover/lean4export "$DEST"
cd "$DEST"
git fetch -q --all 2>/dev/null || true
git checkout -q -- . 2>/dev/null || true   # discard earlier patch edits before switching commits
c=""; used=""
for h in $(git log --format=%h --all -- lean-toolchain); do
  if [ "$(git show "$h:lean-toolchain" 2>/dev/null | tr -d '[:space:]')" = "$TC" ]; then c=$h; used=$minor; break; fi
done
[ -n "$c" ] || for m in $(seq "$minor" -1 0); do
  for h in $(git log --format=%h --all -- lean-toolchain); do
    if git show "$h:lean-toolchain" 2>/dev/null | grep -q "v$major\.$m\."; then c=$h; used=$m; break; fi
  done
  [ -n "$c" ] && break
done
[ -n "$c" ] || { echo "no lean4export commit pins v$major.$minor or lower"; exit 1; }
[ "$used" = "$minor" ] || echo "no lean4export commit pins v$major.$minor; using the last one for v$major.$used"
echo "olean-export at $c ($(git show "$c:lean-toolchain")), built with $TC"
git checkout -q "$c"
echo "$TC" > lean-toolchain
OLEAN_EXPORT_CHECKOUT="$DEST" python3 "$ROOT/scripts/olean-export/patch_lean4export.py"
lake build
ls -la .lake/build/bin/lean4export
