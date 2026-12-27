#!/usr/bin/env bash
# Run from the repository root with lake env bash check.sh [core|full].
# A preconfigured Lean 4.19.0 + Mathlib environment also works.
set -euo pipefail
mode=${1:-full}
case "$mode" in core|full) ;; *) echo "Use core or full" >&2; exit 2 ;; esac
test -f proofs/Through14.lean
lean --version
lean --version | grep -q 'version 4\.19\.0,'
test -n "${LEAN_PATH:-}" || { echo "Use lake env bash check.sh" >&2; exit 2; }
other=$LEAN_PATH
o=$PWD
mkdir -p .proof
lib=$(mktemp -d "$o/.proof/run.XXXXXXXX")
date -u
mkdir -p "$lib"/{CF6753,Sparse,extras,Split,proofs,kernel}
export LEAN_PATH="$lib:$other"
echo "Fresh build in $lib"
shared() {
    local m="$1"
    shift
    lean -j1 -DwarningAsError=true "$@" -o "$lib/$m.olean" "$m.lean"
}
for m in Model Protocol Envelope Law Relabel Checker Complete Box Seven Glue Minimax Numeric Parser NumericProof Binding; do
    shared "CF6753/$m"
done
for m in Decoder Orbit Lift OrbitInput Bags Packed Codec Table Goals Verify Horizon FastGoals FastDAG Fast OrbitFrame OrbitCheck OrbitRows OrbitMaskProof OrbitMasks OrbitVerify Wide WideFit Merge Range Quick Data InOrder Bucket Hash Auto Represent Half; do
    shared "Sparse/$m"
done
shared extras/Whole -DElab.async=false
shared extras/Storage
shared extras/Edges -DElab.async=false
shared Split/Sym
shared proofs/Attainment -DElab.async=false
for t in Partial Packing Words Symmetry; do
    lean -j1 -DElab.async=false -DwarningAsError=true "tests/$t.lean"
done
echo "PASS shared proofs and small controls"
if test "$mode" = core; then exit 0; fi
if command -v sha256sum >/dev/null; then
    digest() { sha256sum -c "$1"; }
else
    digest() { shasum -a 256 -c "$1"; }
fi
(cd certificates && digest SHA256SUMS)
mkdir -p "$lib/src"
for archive in certificates/*.tar.zst; do
    zstd -qdc "$archive" | tar -xf - -C "$lib/src"
done
(cd "$lib/src" && digest "$o/certificates/expanded.sha256") > "$lib/contents.log"
one_start() {
    local tag="$1"
    local m
    mkdir -p "$lib/kernel/$tag"
    while IFS= read -r m; do
        echo "Checking $tag $m"
        lean -j1 -DElab.async=false -DwarningAsError=true -R "$lib/src" -o "$lib/kernel/$tag/$m.olean" "$lib/src/kernel/$tag/$m.lean"
    done < "$lib/src/kernel/$tag/order"
    test -s "$lib/kernel/$tag/Result.olean"
}
pids=()
join_batch() {
    local pid
    local bad=0
    for pid in "${pids[@]}"; do wait "$pid" || bad=1; done
    test "$bad" -eq 0 || return 1
    pids=()
}
workers=${JOBS:-2}
case "$workers" in 1|2|3|4|5|6|7) ;; *) echo "Use JOBS from 1 to 7" >&2; exit 1 ;; esac
for tag in T22100_9 T21110_9 W31100_9 W32000_9 T11111_9 Y41000_9 Z50000_9; do
    one_start "$tag" >"$lib/$tag.log" 2>&1 &
    pids+=("$!")
    if test "${#pids[@]}" -eq "$workers"; then join_batch; fi
done
if test "${#pids[@]}" -gt 0; then join_batch; fi
lean -j1 -DElab.async=false -DwarningAsError=true tests/Mutations14.lean
shared proofs/Through14 -DElab.async=false
lean -j1 -DElab.async=false -DwarningAsError=true FinalAudit.lean | tee "$lib/final.log"
for name in simultaneous14 allFourteen delta14; do
    grep -F "'CF6753.Sparse.Horizon.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$lib/final.log" >/dev/null
done
date -u
echo "PASS simultaneous14 allFourteen delta14"
