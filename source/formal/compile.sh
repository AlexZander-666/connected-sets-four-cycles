#!/usr/bin/env bash
set -eu
cd "$(dirname -- "$0")"
source env.sh
out=${BUILD_DIR:-build}
mkdir -p "$out"
for m in "$@"; do
  [[ "$m" =~ ^[A-Z][a-zA-Z0-9_]*$ ]] || exit 30
  [[ -f "$m.lean" ]] || exit 31
  /usr/bin/time -f "$m user=%U sys=%S wall=%e maxrss_kib=%M status=%x" \
    lean -j1 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
