# Exact online sampling and the cost of preparing a read

**30 December 2026 · Two research drafts**

1. [Preparing a read in exact online sampling](manuscript/preparation.pdf) develops the model, the dependence on the order of the input, the sharp mean for a prescribed six-symbol experiment and its family of optimal profiles. See [the first paper's guide](PREPARATION.md) and [the scope of its formal checks](REVIEW.md).
2. [Terminal memory for optimal preparation](unrestricted/width.pdf) answers the width-179 question left open at the end of the first draft. It gives simultaneous lower bounds, rational constructions and the cost of keeping transitions fixed. See [the second paper's guide](unrestricted/README.md).

The new obstruction concerns the **additional cost of preparation**. We fix the complete six-symbol state laws of the published 179-state machine and still require exact output and minimum read probability for every input and stop. Under those conditions, achieving the optimal mean of $48/15625$ needs at least 183 terminal labels. At least 184 are needed if no input may become worse than in the published table. We exhibit 190 and 191 respectively. The exact widths are open. The original 179-state result for minimum reads alone is unaffected.

## Offline replay

Extract the ZIP to a fresh directory. From the directory containing this file, run the following with CPython 3.11 or newer. Keep all output outside this tree. No optimizer, solver, external Python modules or network access is required.

```sh
set -eu
python3 -IBS run.py --inventory
python3 -IBS run.py
python3 -IBS unrestricted/run.py --all
```

For a shorter check, use `python3 -IBS run.py --quick` and `python3 -IBS unrestricted/run.py --quick`. The two suites are independent entry points. The all mode of the second suite exercises the two published decoders and the shared input data. It does not rerun every theorem check of the first suite.

Both guides also document the optional Lean 4.19.0 and Mathlib v4.19.0 checks. The complete lower bound is a mathematical proof with finite calculations. Only specified parts have been checked in Lean.

## Provenance

The [input sources](SOURCES.md) include preprints B and D. The two Zenodo records [A–B](https://doi.org/10.5281/zenodo.25738437) and [C–F](https://doi.org/10.5281/zenodo.25758249) refer to those earlier publications. Neither local draft has a DOI. The earlier reading guide has been retained verbatim as `PREPARATION.md`, including its historical open questions.

The earlier manuscript collection is included in this edition. 
