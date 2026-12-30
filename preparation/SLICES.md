# Exact online sampling with a shared transition table

**30 December 2026 · Eleven research drafts**

[Read the new results](unrestricted/shorter-q/README.md) · [Scope of the new Lean checks](unrestricted/shorter-q/LEAN.md) · [Earlier seven papers](COMMON.md)

How much must the last answer of an exact sampler change when its input profile changes? The four papers below ask this question at a fixed state limit. All four keep the six-letter memory law of [the 179-state example](exact/data/machine179.json). Optimal reading and the minimum average loss of preparation at the next step are required together. The results concern this model throughout.

1. [Editing a transition table](unrestricted/shorter-q/edits.pdf) gives the least number of changing terminal answers attainable under two separate row budgets and under their sum.
2. [Two moving states](unrestricted/shorter-q/rank.pdf) determines the minimum sensitivity in one direction with fourteen changing answers on a slice. The rank argument also limits the possible optimizers.
3. [Sharp sensitivity bounds](unrestricted/shorter-q/sensitivity.pdf) gives the complete trade-off at widths 187 and 189. At width 188 it gives the first two pieces and a lower bound for the rest.
4. [An algebraic threshold](unrestricted/shorter-q/endpoint.pdf) continues the width-188 trade-off across three further intervals and proves a bound beyond the last exact interval.

## Replay

Extract the ZIP into an empty directory. From the directory containing this guide, use CPython 3.11 or newer with assertions and the standard library. The Python checks run offline. Write logs, emitted tables and any other new files outside the extracted tree.

```sh
set -eu
python3 -IBS run.py --inventory
python3 -IBS unrestricted/shorter-q/run.py --quick
```

The following command runs the four new papers' full suite. This can take more than an hour on a laptop. The full suite includes checks of algebraic endpoints and repeated decoding of all 3,150 history classes.

```sh
set -eu
python3 -IBS unrestricted/shorter-q/run.py
```

For an itemized list run `python3 -IBS unrestricted/shorter-q/run.py --list`. This includes the arguments for each script when starting in the `unrestricted` directory. From the root, `python3 -IBS unrestricted/shorter-q/run.py --only shorter-q/refined critic-complete/audit` checks the reduced incidence search and an independent reconstruction of the interval certificates.

## Earlier papers

[COMMON.md](COMMON.md) gives the reading order, the shared model, and the commands for all six earlier Python suites. Follow the individual guides for optional Lean and TeX steps. The new guide describes which implications still require a mathematical argument.

The earlier manuscript collection is included in this edition. [COMMON.md](COMMON.md)

[Sources](SOURCES.md) identifies the preprints archived on Zenodo in [A–B](https://doi.org/10.5281/zenodo.25738437) and [C–F](https://doi.org/10.5281/zenodo.25758249). The eleven subsequent papers in this kit are local drafts with no DOI. None of their results changes the published read-only example.
