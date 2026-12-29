#!/usr/bin/env bash
# Independent recheck. Execute from a fresh extraction using lake env.
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -eq 0
lean --version | grep 'version 4.19.0,'
test -n "$LEAN_PATH"
python3 -IBS -c 'import sys; assert sys.version_info >= (3,11)'
python3 -IBS check-files.py --bounds
workers=${JOBS:-4}
python3 -IBS -c 'import sys; assert 1 <= int(sys.argv[1]) <= 8' "$workers"
test ! -e bound-build
o=$PWD
mkdir bound-build
lib=$PWD/bound-build/lib
source ./core.inc
# Resolve dependencies before changing working directory.
LEAN_PATH=$(python3 -IBS -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')
export LEAN_PATH
cp -R Bounds bound-build/Bounds
cd bound-build
mkdir "$lib/Bounds"
python3 -IBS Bounds/generate.py Bounds/Probes.lean
python3 -IBS Bounds/blocks.py | cmp - Bounds/StateCount.lean
python3 -IBS Bounds/joint.py
python3 -IBS Bounds/gap.py
build_bound() {
    echo "checking Bounds/$1"
    lean --exitOnPanic -t0 -j1 -s65536 -DElab.async=false -DwarningAsError=true \
        -o "$lib/Bounds/$1.olean" "Bounds/$1.lean"
}
for mod in Separation Testing Joint Shift GuardTests Probes StateCount; do build_bound "$mod"; done
for d in 14 15; do
    python3 -IBS Bounds/tight/pack.py "$d"
    build_bound "Columns$d"
    python3 -IBS Bounds/tight/prove.py "$d" "$workers" | tee "tight$d.log"
done
build_bound Audit | tee audit.log
python3 -IBS Bounds/audit.py
