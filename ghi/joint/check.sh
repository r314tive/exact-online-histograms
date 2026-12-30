#!/usr/bin/env bash
# Run in a matching EF Mathlib environment, with a new output directory.
set -euo pipefail
test "$#" = 2 || { echo "usage: bash check.sh NEW-DIR full|smoke" >&2; exit 2; }
case "$2" in full|smoke) ;; *) exit 2 ;; esac
driver="$(cd "$(dirname "$0")" && pwd)/run.py"
test -n "$LEAN_PATH"
lean --version | grep 'version 4.19.0,'
python3 -IBS "$driver" extract "$1"
cd "$1"
# Keep all preliminary checks of the pinned, unmodified shell script.
# Redirect only the final call to the extended replay.
prefix=$(python3 -IBS - <<'PY'
from pathlib import Path
src=Path('check.sh').read_text()
call='exec python3 -IBS replay.py "$@"'
assert src.rstrip().endswith(call) and src.count(call)==1
print(src.rstrip()[:-len(call)])
PY
)
export CHECK_CONCRETE=1 JOINT_DRIVER="$driver" JOINT_MODE="$2"
args=()
if test "$2" = smoke; then args=(--smoke); fi
exec /bin/bash -c "$prefix
"'exec python3 -IBS "$JOINT_DRIVER" "$JOINT_MODE"' ./check.sh ${args[@]+"${args[@]}"}
