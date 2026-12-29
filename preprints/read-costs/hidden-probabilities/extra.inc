mkdir -p "$lib/Bounds"
for f in OrbitCost TwoRows ObservedSplit Overlap PrivateCoin Redirect ObservableLaw Excess Peak Shadow PairTrace Capacity Refill Bridge Splice ShadowRange Rectangle EveryClass Mixture TailBound GridGap LowerGap Digit Phase PhaseStep Tags Tail Window Endpoint Spectrum FinitePhase Truncate FullSpectrum StateTrade Anchors Bounds/Separation WitnessLength TailCost TailEntry Barrier Levels SplitMark; do
    echo "$f.lean"
    lean --exitOnPanic -t0 -j1 -s65536 -DElab.async=false -DwarningAsError=true -o "$lib/$f.olean" "$f.lean"
done
