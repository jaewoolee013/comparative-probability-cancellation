#!/bin/sh
# Rebuild in an isolated directory. Keep all logs for inspection.
set -eu
cd "$(dirname "$0")"
mode=${1:-main}
case "$mode" in numeric|main|full|nine) ;; *) echo 'Usage: sh verify.sh [nine|numeric|main|full]' >&2; exit 2;; esac
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
root=$PWD
mkdir -p build
dir=$(mktemp -d "$root/build/$mode.XXXXXX")
echo "Outputs in $dir"
cp data/f_certificates.json checks/*.py checks/sweep.cpp "$dir/"
if test "$mode" = main || test "$mode" = full; then cp -R lean "$dir/lean"; fi
cd "$dir"
python3 inverse.py > inverse.log
python3 order9.py > order9.log
for f in inverse.log order9.log ranking9.csv; do cmp "$f" "$root/expected/$f"; done
cat order9.log
echo NINE_OK
if test "$mode" = nine; then exit 0; fi
python3 blocks.py > blocks.log
cmp blocks.log "$root/expected/blocks.log"
"${CXX:-c++}" -std=c++17 -O3 -UNDEBUG sweep.cpp -o sweep
./sweep < derived.txt > sweep.log
cmp sweep.log "$root/expected/sweep.log"
echo NUMERIC_OK
if test "$mode" != numeric; then python3 replay.py "$mode"; fi
