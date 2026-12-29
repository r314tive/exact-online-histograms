#!/usr/bin/env bash
# Fresh, separate recheck of the conditional cost of the prescribed observation.
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -eq 0
lean --version | grep 'version 4.19.0,'
test -n "$LEAN_PATH"
python3 -IBS -c 'import sys; assert sys.version_info >= (3,11)'
python3 -IBS check-files.py
workers=${JOBS:-4}
python3 -IBS -c 'import sys; assert 1 <= int(sys.argv[1]) <= 8' "$workers"
test ! -e bound-build
o=$PWD
mkdir bound-build
lib=$PWD/bound-build/lib
source ./core.inc
source ./extra.inc
python3 -IBS Bounds/quiet.py --check
python3 -IBS Bounds/events.py --check
build_extra() {
    echo "$1.lean"
    lean --exitOnPanic -t0 -j1 -s65536 -DElab.async=false -DwarningAsError=true \
        -o "$lib/$1.olean" "$1.lean"
}
for f in Bounds/Testing Bounds/Joint Bounds/Shift Localized Footprint NewMass Events \
         Quiet10 Quiet11 Quiet12 Quiet13 Quiet14 Body; do
    build_extra "$f"
done
cp -R Bounds bound-build/Bounds
LEAN_PATH=$(python3 -IBS -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')
export LEAN_PATH
cd bound-build
python3 -IBS Bounds/tight/pack.py 15
build_extra Bounds/Columns15
python3 -IBS Bounds/tight/prove.py 15 "$workers"
cd "$o"
build_extra Early
build_extra FirstCost
python3 -IBS tests/check_levels.py
