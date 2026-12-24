#!/usr/bin/env bash
# Build the frugal bounded-memory Lean front end for one toolchain (v4.33-v4.34).
#   scripts/build-frugal.sh [toolchain] [dest]
#     default leanprover/lean4:v4.34.0-rc2, infra/frugal
set -euo pipefail
TC=${1:-leanprover/lean4:v4.34.0-rc2}
ROOT=$(cd "$(dirname "$0")/.." && pwd)
DEST=${2:-$ROOT/infra/frugal}
SRC="$ROOT/scripts/frugal"

if [[ ! "$TC" =~ ^leanprover/lean4:v4\.(33|34)\.[0-9]+(-rc[0-9]+)?$ ]]; then
  echo "frugal: unsupported toolchain $TC (verified for Lean v4.33-v4.34 releases and RCs)" >&2
  exit 2
fi

mkdir -p "$DEST"
for f in Frugal.lean frugal_text.cpp lakefile.lean; do
  cp "$SRC/$f" "$DEST/$f"
done
rm -f "$DEST/lake-manifest.json"
printf '%s\n' "$TC" > "$DEST/lean-toolchain"
cd "$DEST"
lake build
test -x .lake/build/bin/frugal
ls -la .lake/build/bin/frugal
