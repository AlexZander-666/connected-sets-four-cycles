#!/usr/bin/env bash
# Run from a source extraction; all generated objects stay below experiments/$stage.
set -euo pipefail
umask 077
cd "$(dirname -- "$0")"
stage=$1
shift
[[ $stage =~ ^[a-zA-Z0-9_-]+$ ]]
if (($# == 0)); then read -r -a mods <full.modules; set -- "${mods[@]}"; fi
[[ "$*" == "$(cat full.modules)" ]]
mkdir -p experiments logs
mkdir "experiments/$stage" "logs/$stage"
export BUILD_DIR="experiments/$stage/build"
mkdir "$BUILD_DIR"
source env.sh
log="logs/$stage"
dir="experiments/$stage"
date -u +%FT%T.%NZ
sha256sum "${@/%/.lean}" Audit.lean lean-toolchain lakefile.toml lake-manifest.json full.modules \
  compile.sh stagecheck.sh env.sh audit.py audit_tests.py verify_deps.py >"$log/sources.sha256"
python3 -IB verify_deps.py "$base" >"$log/deps.log" 2>&1
cat "$log/deps.log"
python3 -IB audit.py build "$@" >"$dir/Audit.lean"
cmp Audit.lean "$dir/Audit.lean"
bash compile.sh "$@" >"$log/build.log" 2>&1
/usr/bin/time -o "$log/audit.time" -f 'audit user=%U sys=%S wall=%e maxrss_kib=%M status=%x' \
  lean -j1 -DwarningAsError=true Audit.lean >"$log/audit.log" 2>&1
python3 -IB audit.py check "$@" <"$log/audit.log"
python3 -IB audit_tests.py "$log/audit.log" "$@" >"$log/controls.log" 2>&1
cat "$log/controls.log"
for m in "$@"; do
  /usr/bin/time -f "$m user=%U sys=%S wall=%e maxrss_kib=%M status=%x" \
      leanchecker -v "$m" >>"$log/replay.log" 2>&1
done
python3 -IB - "$log" "$@" <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1])
ms = sys.argv[2:]
assert re.findall(r'^replaying (\S+)$', (log/'replay.log').read_text(), re.M) == ms
for name in ['build.log','replay.log']:
    raw = (log/name).read_text()
    assert re.findall(r'^(\S+) user=.*status=0$', raw,re.M) == ms
    assert not re.search(r'\b(?:error|warning|panic|sorryAx)\b',raw)
    print(name,len(ms),'verified outputs')
PY
sha256sum -c "$log/sources.sha256"
date -u +%FT%T.%NZ
echo "$stage OK"
