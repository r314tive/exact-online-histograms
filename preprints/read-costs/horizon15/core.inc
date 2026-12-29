mkdir -p "$lib"/{CF6753,Sparse,extras,Split,kernel,proofs}
export LEAN_PATH="$lib:$LEAN_PATH"
echo "Building common library"
date -u
uname -sm
lean --version
build_lean() {
    echo "$1"
    local flags=()
    case "$1" in
      extras/Whole|extras/Edges|proofs/Attainment) flags=(-DElab.async=false);;
    esac
    lean -t0 -j1 -DwarningAsError=true ${flags[@]+"${flags[@]}"} -o "$lib/$1.olean" "$1.lean"
}
for m in Model Protocol Envelope Law Relabel Checker Complete Box Seven Glue Minimax Numeric Parser NumericProof Binding; do
    build_lean "CF6753/$m"
done
cd "$o"
for m in Decoder Orbit Lift OrbitInput Bags Packed Codec Table Goals Verify Horizon FastGoals FastDAG Fast OrbitFrame OrbitCheck OrbitRows OrbitMaskProof OrbitMasks OrbitVerify Wide WideFit Merge Range Quick Data InOrder Bucket Hash Auto Represent Half; do
    build_lean "Sparse/$m"
done
for m in extras/Whole extras/Storage extras/Edges Split/Sym proofs/Attainment; do build_lean "$m"; done
build_lean Tagged
build_lean BatchGroups
