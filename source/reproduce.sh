#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname -- "$0")"
sha256sum -c --quiet SOURCE.sha256
for name in first census; do
  tool=census.py
  if test "$name" = first; then tool=first_check.py; fi
  python3 -IB "$tool" | diff -u "$name.log" -
  echo "$name matches"
done
cd formal
bash stagecheck.sh Fresh
export BUILD_DIR=experiments/Fresh/build
source env.sh
python3 -IB ../checks/mutations.py Readback
cd ..
sha256sum -c --quiet SOURCE.sha256
