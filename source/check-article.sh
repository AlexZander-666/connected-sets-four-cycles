#!/usr/bin/env bash
# Run once after reproduce.sh, from the same extraction.
set -euo pipefail
cd "$(dirname -- "$0")"
sha256sum -c --quiet SOURCE.sha256
cd formal
export BUILD_DIR=experiments/Fresh/build
source env.sh
for m in Audit Release; do
  lean -j1 -DwarningAsError=true -o "$BUILD_DIR/$m.olean" "$m.lean" >"logs/Fresh/$m.log" 2>&1
  leanchecker -v "$m" >"logs/Fresh/$m.replay" 2>&1
  grep -Fx "replaying $m" "logs/Fresh/$m.replay"
done
cmp logs/Fresh/Audit.log logs/Fresh/audit.log
cat logs/Fresh/Release.log
printf '%s\n' 'import Release' 'example : Article.Claim := Article.verified' '#print axioms Article.verified' |
  lean -j1 -DwarningAsError=true --stdin
cd ..
sha256sum -c --quiet SOURCE.sha256
