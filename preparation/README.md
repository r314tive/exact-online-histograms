# Sensitivity of an exact online sampler

**30 December 2026 · Fifteen research drafts**

[Guide and runnable examples](unrestricted/stop-seven/README.md) · [Lean 4 checks](unrestricted/stop-seven/LEAN.md) · [Previous eleven papers](SLICES.md)

A sampler can save work by preparing the old part of its last answer before reading the final letter. With a fixed memory law after six letters, many exact samplers reach the least mean shortfall of preparation. We ask how strongly their output distributions must respond to a change in the desired shortfall profile. Each design uses one transition table over the whole family of profiles.

Four papers complete the comparison at widths 188 and 189 and examine what can be learned from the observed output laws.

1. [The value of one more state](unrestricted/stop-seven/displaced.pdf) gives both sensitivity curves when only 21 terminal responses may change. It determines the open interval where an extra state helps and proves that a strict improvement replaces at least two of the old stationary laws.
2. [The last plateau](unrestricted/stop-seven/plateau.pdf) completes the width-188 curve without the limit of 21. The maximum relative saving in first sensitivity from one extra state is 31.82% without the limit and 1.29% with it. These percentages refer to the mathematical constants of the model.
3. [Recognizing minimum-price slices](unrestricted/stop-seven/joint.pdf) shows when four vertex tests can miss changes. It derives exact query costs for a class of polynomial laws with a bounded number of fair random bits.
4. [How many terminal laws depend on both parameters?](unrestricted/stop-seven/spectrum.pdf) gives 42 attainable triples at a specified point of the frontier. A particular earlier table permits only 35.

The distribution of memory after each ordered six-letter history is prescribed by [machine179](exact/data/machine179.json). We impose exact sampling and minimum reads for every word through length eight. None of the four papers resolves the minimum width for optimal reads alone.

## Reproduction

Extract into an empty directory. From the directory of this file, use CPython 3.11 or newer with assertions and the standard library. Run the following for a short check. All Python calculations run offline.

```sh
set -eu
python3 -IBS run.py --inventory
python3 -IBS unrestricted/stop-seven/run.py --quick
```

The full suite for the four new papers verifies the complete inventory again at both ends. This can take more than an hour. Write any outputs outside the extracted tree.

```sh
set -eu
python3 -uIBS unrestricted/stop-seven/run.py
```

For the exact command list use `python3 -IBS unrestricted/stop-seven/run.py --list`. For one job use `python3 -IBS unrestricted/stop-seven/run.py --only stop-seven/newton6`. The [guide](unrestricted/stop-seven/README.md) identifies independent tests, hypotheses, negative controls and limits of each part. The archive includes earlier paper sources, compressed input tables, all seven preceding Python suites and the source of the Lean checks. Lean, Mathlib and TeX are optional external build dependencies.

## Provenance

The earlier manuscript collection is included in this edition. [SLICES.md](SLICES.md)

The original six preprints on Zenodo are cited in [SOURCES.md](SOURCES.md) and archived in [A–B](https://doi.org/10.5281/zenodo.25738437) and [C–F](https://doi.org/10.5281/zenodo.25758249). The fifteen subsequent drafts in this kit have no DOI.
