#!/bin/sh
# Run from the root of a fresh, extracted copy of Supplement S1.
set -eu
export LC_ALL=C
unset PYTHONOPTIMIZE
mode=${1:-full}
case "$mode" in
 sample) python3 elicitation.py; exit 0;;
 quick|full) ;;
 *) echo 'Usage: sh verify.sh [sample|quick|full] [workers]' >&2; exit 2;;
esac
test ! -e build || { echo 'Use a fresh directory. build/ already exists.' >&2; exit 2; }
mkdir build
cp src/*.lean Partial.lean build/
python3 elicitation.py > build/elicitation.txt
cd build
export LEAN_PATH=.
lean --version
for name in Core Vector Sound LowerData Lower Events Normalize Distinct Logic Lin Weak Check Els BridgeCore Partial; do
 echo "Compiling $name"
 lean -t0 -o "$name.olean" "$name.lean" > "$name.log" 2>&1 || { cat "$name.log"; exit 1; }
done
for name in local_iff exact_obstruction; do
 grep -Fx "'F7.Partial.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Partial.log
done
python3 ../lower.py
mkdir cert
c++ -std=c++17 -O3 -pthread ../generator/gen.cpp -o gen
./gen cert 2> gen.log || { tail gen.log; exit 1; }
tail -2 gen.log
c++ -std=c++17 -O3 ../direct.cpp -o direct
./direct cert
python3 ../negative.py
python3 - <<'PY'
from pathlib import Path as P
import hashlib
s=''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  ./'+f.name+'\n' for f in sorted(P('cert').glob('*.txt')))
P('cert.sha256').write_text(s)
if s != P('../reference/cert.sha256').read_text():
    raise SystemExit('Certificate byte mismatch. Investigate before claiming an identical replay.')
print('Manifest verified:',hashlib.sha256(s.encode()).hexdigest())
PY
if test "$mode" = quick; then echo 'QUICK_OK (excludes kernel replay of the large tree)'; exit 0; fi
python3 -u ../replay.py "${2:-4}" > replay.log 2>&1 || { tail -40 replay.log; exit 1; }
tail -18 replay.log
lean -t0 -s 65536 -o Bridge.olean Bridge.lean > Bridge.log
grep -Fx "'F7.Audit.f7_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]" Bridge.log
echo FULL_OK
