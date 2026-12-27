# Source only in this directory. Direct lean -j1 consumes existing read-only package builds.
set -eu
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
base=${SPARK_LEAN_PACKAGES:-$HOME/.cache/spark-lean-validation-cdea998e26b1/packages}
leanbin=${SPARK_LEAN_BIN:-$HOME/.cache/spark-lean-toolchain/lean-4.33.1-linux_aarch64/bin}
export PATH="$leanbin:$PATH"
export LEAN_PATH="$PWD/${BUILD_DIR:-build}"
for d in Cli LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do
  p="$base/$d/.lake/build/lib/lean"
  if test -d "$p"; then LEAN_PATH="$LEAN_PATH:$p"; fi
done
export TMPDIR="$PWD/experiments"
