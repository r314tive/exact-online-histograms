# Optimal preparation in exact online sampling

**30 December 2026 · Four research drafts**

1. [Preparing a read](manuscript/preparation.pdf) studies when part of an exact answer can be selected before seeing the final symbol. [First guide](PREPARATION.md)
2. [Terminal memory](unrestricted/width.pdf) gives lower bounds and explicit machines for the optimal mean loss with a fixed experiment after six symbols. [Second guide](unrestricted/README.md)
3. [Switching costs](unrestricted/addenda/switching.pdf) asks which rows of one table must change to handle several optimal profiles. [Third guide and examples](unrestricted/addenda/README.md)
4. [How many output laws must change?](unrestricted/variation/responses.pdf) determines the price of changing terminal responses for any family of profiles under a common transition table. [Fourth guide and examples](unrestricted/variation/README.md)

For the fixed five-symbol experiment shared by the papers, we prescribe the **full state law** of [machine179](exact/data/machine179.json) for each ordered six-letter word. The first paper also treats general alphabet sizes and unrestricted experiments. A machine of width 179 still solves the original minimum-read problem. We do not determine the absolute minimum width for that problem.

Two 191-state machines in the third draft solve different problems. In one, all transitions stay fixed and the twenty varying terminal responses split into independent groups of twelve and eight. The other prescribes every branch law. For that family, five parameter pairs suffice to witness the full tradeoff between width and varying transitions. With continuity required, even all finite subsets together can miss an obstruction.

The fourth paper separates a witness made of profiles from a list of extrema. For example, an open convex family can require all fourteen one-sided optimization queries even though its first price is eight. A witness for that price can always be chosen on at most four profiles with the second parameter held fixed. The construction in this draft prioritizes the number of varying responses. Its total label counts are upper bounds.

## Replay

Extract into an empty directory and start in the directory containing this file. Keep logs and generated files outside the extracted tree. The checks use CPython 3.11 or newer with assertions, the standard library and the included data. No network access or numerical solver is required. The fourth suite can run independently.

```sh
set -eu
python3 -IBS run.py --inventory
python3 -IBS unrestricted/variation/run.py --all
```

For all four suites, run the following in the same directory.

```sh
set -eu
python3 -IBS run.py
python3 -IBS unrestricted/run.py --all
python3 -IBS unrestricted/addenda/run.py --all
python3 -IBS unrestricted/variation/run.py --all
```

All four entry points also accept `--quick`. The paper guides describe the optional Lean 4.19.0 checks. They cover specified parts of the proofs. The Python checks establish finite premises and verify concrete tables.

## Provenance

The [source register](SOURCES.md) identifies the earlier work archived on Zenodo in [A–B](https://doi.org/10.5281/zenodo.25738437) and [C–F](https://doi.org/10.5281/zenodo.25758249). Those DOIs identify earlier works only. None of the four local drafts has a DOI.

The earlier manuscript collection is included in this edition. [SWITCHING.md](SWITCHING.md)
