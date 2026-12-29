# The price of a state limit in exact online sampling

Ilmar Yunusov · 29 December 2026

This supplement contains the manuscript source, five explicit rational
samplers, two ways to verify their laws, and programs for the finite
parts of the lower bounds. The state budget is a width. The current
position is available to the policy at no charge. The sample size and
alphabet size both equal K. The horizon is K + 3.

For five letters, exact answers alone need 126 states. The least worst
cumulative read excess is 1/84 at every width from 126 to 133. Attaining
zero excess needs at least 162 states and is possible at width 179.
The minimum width in this interval remains open.

## Reproduce the checks

Extract the ZIP into an empty directory. From its root use CPython 3.11
or later with the standard library and assertions enabled. No network,
database, optimization package or theorem prover is needed.

```sh
python3 -IBS check.py
```

Use the name of your Python executable in place of `python3`. For example,
with the Windows Python launcher and Python 3.12, run `py -3.12 -IBS check.py`.
The five witness generators write ASCII JSON followed by one LF byte.
Keep the original file bytes when extracting or copying the supplement.
The checker compares the generated and stored bytes exactly.

The expected last line begins with `PASS complete supplement`. Check
the exit status as well. If saving the output, put it outside the
extracted directory. The inventory includes every file except
`SHA256SUMS` itself. It detects changes relative to the supplied copy.
It cannot authenticate the publisher.

For a quick check, choose one of the following commands.

```sh
python3 -IBS check.py --inventory
python3 -IBS check.py --upper
python3 -IBS check.py --lower
```

To verify just the width-179 machine against the checker from the
[earlier collection](https://doi.org/10.5281/zenodo.25738437), run

```sh
python3 -IBS clock/challenge.py clock/machine179.json
```

The generator and the tests use exact rational or integer arithmetic
for decisions. The supplied tables suffice to check the upper bounds.
The programs do not repeat the search for the witnesses.

## The five witnesses

The state counts in the middle column are for the three decisions
following the initial K letters. The maximum over these counts is the
width. Every listed machine attains the minimum possible read probability
at every prefix. The last column concerns how much of a read answer can
be chosen before the letter is seen. This is a separate objective in
Section 8 of the paper.

| File in `clock/` | Layer sizes | Worst cumulative preparation deficit |
| --- | --- | --- |
| `small3.json` | 10, 28, 28 | 1/5 |
| `small4.json` | 35, 75, 63 | 3/35 |
| `machine179.json` | 126, 179, 176 | 17/252 |
| `single181.json` | 126, 181, 171 | 2/63 |
| `weighted181.json` | 126, 181, 171 | 2/63 |

* `clock/CHALLENGE.md` specifies the joint skip and read measures, the
  timing of decisions, the initial indexing and the JSON encoding.
* `clock/challenge.py` pushes probability forward and enumerates
  position subsets. `clock/backward.py` evaluates the laws backwards
  and checks binomial products with integer scales. It also checks
  reachability and rejects deliberately damaged examples.
* `clock/small/machine.py` generates the two smaller examples. The
  other three generators bear the names of their JSON files.
  `check.py` regenerates each witness and compares every byte.
* `clock/localcheck.py` checks the row identities. `clock/order.py`
  and `clock/coupling.py` verify preparation, keep track of the order
  of the last letters and compare the witnesses. In particular, changing
  the order can change the preparation cost with the same histogram.

There are 390, 2,940 and 19,530 checks at the last three stopping
positions for K = 3, 4 and 5, respectively, per machine. This reduction
is valid because the exhibited machines retain just the histogram at
time K. They retain more information later. The lower bounds allow
arbitrary order dependence and real probabilities.

## Lower bounds

The roles of the finite checks are different.

| Paper | Program in `proof/` | What it checks |
| --- | --- | --- |
| Section 2 | `inequalities.py` | Examples of the local counting inequalities and scalar bounds. The proof for all K is in the text. |
| Section 3 | `projection.py` | Row identities, 537,812 incidence cases, endpoint arithmetic for the excess bound 31/3192. |
| Section 4 | `probes.py`, `rectangle_check.py` | Exact probe values and a labelled enumeration supporting the covering proof. |
| Section 5 | `robust.py`, `robust_cover.py` | Strict estimates at 1/10,000 and the critical covers. |
| Section 6 | `profile_rank.py`, `profile_compare.py` | Exclusion up to charge 13 by integer linear algebra and, independently, by comparison of two rows. |
| Section 7 | `equality.py` using `profile_compare.py` | Enumeration at charge 14 including repeated rectangles, all relabellings, the exceptional cases in the full-support argument and a witness for each final exclusion. |

For the last calculation the program reaches 1,311 labelled choices.
The skip-rate condition leaves 516, forming 38 orbits. The printed
indices and hexadecimal masks are those in the paper. These are
necessary conditions on any putative policy. A surviving mask at an
intermediate stage does not give a feasible machine.

The proofs reducing general policies to these finite calculations,
the comparisons using nonnegative occupations and the remaining
inequalities are mathematical arguments in the paper. This supplement
does not formalize them in a proof assistant.

## Manuscript and rights

`paper/price-of-a-state-limit.tex` is a self-contained LaTeX source.
It uses the AMS article class, standard AMS packages, booktabs, xcolor
and hyperref. The PDF was typeset with Tectonic. See `RIGHTS.md`
for the division between CC BY 4.0 and MIT, and `MIT.txt` for the
software license. The previous collection has DOI
[10.5281/zenodo.25738437](https://doi.org/10.5281/zenodo.25738437).

