# Exact online sample histograms

Ilmar Yunusov · 29 December 2026 · Research preprints and reproducibility supplement

A stream might end just after you lose the chance to see its next letter.
Can you still give the histogram of a uniform sample without replacement?
If you can, which letters did you really have to inspect?

## A five-letter experiment

Open [five-letters.html](five-letters.html) locally. Switch any letter
and change the stopping point to see all 30 equally likely runs of the
same policy. The demonstration is self-contained, in English and Russian.

On AABBB a correct sampler needs probability at least 9/10 of seeing
a B. At the one-step minimum read probabilities the three chances to
see a first B together carry at most 5/6. The difference is 1/15.
The first paper proves this lower bound, matches it on all inputs
in the minimax sense, then studies how such losses accumulate.

## A question you can test

Can a five-letter sampler meet every one-step minimum through position
eight with fewer than **281** states, with the position given for free?
At least **136** states are necessary. The number of states differs from
the number of bits. The [challenge format](clock/CHALLENGE.md) lets you
test a new machine against every initial histogram and continuation.
A separate number measures how often it can commit to the old part of
a read before seeing the new letter.

## Reproduce the results

Extract the archive into its own empty directory. From that directory,
with CPython 3.11 or later, run

```sh
python3 -IBS verify.py
```

The run ends with `PASS both papers and all four suites`. It checks all
listed SHA-256 digests, then runs the four suites and cross-checks the
manuscript tables, finite identities and demonstration. No network
access, third-party packages, database, optimizer or Lean installation
is needed. The digests detect file changes relative to this copy.
For the small example alone use `python3 -IBS checks/example.py`.
For individual suites run `python3 -IBS verify.py` inside the
corresponding directory.

| Paper | Directory | What the computations cover |
| --- | --- | --- |
| [A. The read complexity of exact online sample histograms](paper/01-read-complexity.tex) | `part1/` | The 30 tapes, two-step formula, 547 primal–dual cases for 66 triples and full-history replays |
| A | `part2/` | All seven initial shapes at K=5 through horizons 10 and 11, alternate witnesses at 11, finite composition and precision checks |
| A | `binary/` | Overlapping-window potential, rational logarithm bounds, cycle policies, sensitivity tests and an alternative set of conditional answers |
| [B. The state cost of optimal reads in online histogram sampling](paper/02-state-cost.tex) | `clock/` | Finite checks of lower-bound inequalities, preparation through K+3, explicit machines, independent JSON replay and rejection controls |

Paths in Sections 12 and 13 of A refer to `binary/`. The three
directories for A reflect different verification methods in one paper.
The LaTeX files are self-contained, including their bibliographies.
Use a standard TeX installation with AMS classes, booktabs, xcolor and
hyperref, or Tectonic. For example, from `paper/` run

```sh
tectonic 01-read-complexity.tex
tectonic 02-state-cost.tex
```

## What the evidence establishes

The finite certificates use exact integer or rational arithmetic.
Some were found using numerical optimization. The search is unnecessary
for verification. The companion proofs establish the unbounded
statements. These two manuscripts have not been formally verified in
Lean. AI tools assisted with the mathematical work, implementation and
writing. These are drafts for scrutiny, with no claim of external peer
review. [Related work](RELATED.md) explains the comparisons and their limits.

Paper A uses horizon 11 at K=5 to refute the proposed onset at 2K+1.
An [earlier formal proof](https://github.com/r314tive/exact-online-histograms)
covers K=5 through 14. It is separate from the present supplement.
Paper A does not identify the first positive horizon for K=5 or claim a
closed form for the logarithmic coefficient. Paper B gives an exact
preparation deficit, with bounds on stochastic width. The measured
costs are symbol inspections and states. They do not predict elapsed
time or observer overhead in a database engine.

The fixed-stop assumption matters. A stop chosen by looking at private
read decisions would require a different proof.

## Reuse and citation

Cite the particular manuscript by author, title, version date and
section, and identify any modified witness. The text, typesetting and
original data are under CC BY 4.0. Original code is under MIT.
See [RIGHTS.md](RIGHTS.md) and [MIT.txt](MIT.txt).

