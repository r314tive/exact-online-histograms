#!/usr/bin/env bash
# Execute under lake env, in a fresh extracted copy.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--smoke) ;;
  *) echo "usage: bash check.sh [--smoke]" >&2; exit 2 ;;
esac
test "$#" -le 1
lean --version | grep 'version 4.19.0,'
test -n "$LEAN_PATH"
python3 -IBS check-files.py "$@"
test ! -e lib
test ! -e kernel
test ! -e export
python3 -IBS -c 'import sys; assert sys.version_info >= (3,11)'
python3 -IBS tests/check_format.py
python3 -IBS tests/check_orbits.py
python3 -IBS tests/check_transport.py
o=$PWD
lib=$PWD/lib
source ./core.inc
source ./extra.inc
python3 -IBS tests/check_local.py
lean --exitOnPanic -t0 -j1 -s65536 -DwarningAsError=true Replay.lean
python3 -IBS tests/reject.py
for t in tests/Groups.lean tests/Packing.lean tests/Partial.lean tests/Symmetry.lean tests/Words.lean; do
    echo "$t"
    lean --exitOnPanic -t0 -j1 -s65536 -DElab.async=false -DwarningAsError=true "$t"
done
exec python3 -IBS replay.py "$@"
