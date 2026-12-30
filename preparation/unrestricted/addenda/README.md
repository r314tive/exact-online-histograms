# Switching costs in exact online sampling

**30 December 2026 · Research draft**

[Paper](switching.pdf) · [LaTeX source](switching.tex) · [Combined guide](../../README.md) · [Terminal memory](../width.pdf)

The alphabet and sample both have size five. At every stop through eight, the output law must be exact and the read rate minimal on every ordered input. We retain the complete state laws of [machine179](../../exact/data/machine179.json) after six letters. At the final step the mean preparation deficit must be optimal, $48/15625$. The parameters $p,q$ range over pairs of four-coordinate probability vectors. Each parameter pair specifies the final loss on every word. Labels have common indices across the family.

## Two different questions

* **Free branch laws, fixed transition table.** Count terminal responses that have to vary as functions on the family. For all optimal profiles together the answer is twenty. The table [separated191](../static-review/first/separated191.json) has 171 constant labels, twelve varying with $p$ alone and eight varying with $q$ alone. The eight are forced on any set with nonconstant $q$. Twelve more are forced under the strict separation in Theorem 2.1, for example when $p$ takes two distinct vertex values. The proof allows any finite width. Twenty is not the price on every subfamily.
* **Prescribed branch laws, variable transitions.** Preserve all branch laws of [affine191](../critique30/affine191.json), including their masses. Count terminal labels at an integer budget $r$ on varying transition rows. Theorems 3.1 and 4.1 give $N_r$ for every nonempty set. At most five points witness the entire sequence without continuity. Five are sometimes necessary. On the full product the answer is $191+\max(0,4-r)$. A different choice of branch laws can keep all transitions fixed at width 191.

The two counts concern whole rows, including all their probabilities. They do not measure execution time. Neither question imposes smoothness unless stated. None of the formulas is a lower bound for every prefix experiment or for the original minimum-read problem alone.

## Try the three-point example

Run these commands from the extracted `preparation/` directory, using CPython 3.11 or newer. Keep all generated output outside that directory. The inventory rejects additional files and symlinks.

```sh
set -eu
s=unrestricted/addenda
python3 -IBS "$s/run.py" --inventory
python3 -IBS "$s/prices.py" "$s/edge.json" --r 6
out=$(mktemp -d ../switching-example-XXXXXX)
python3 -IBS "$s/prices.py" "$s/edge.json" --r 7 --emit 1 > "$out/edge190.json"
python3 -IBS "$s/separated.py" --emit 1/4,1/4,1/4,1/4 1/2,1/3,1/9,1/18 > "$out/common191.json"
for f in "$out"/*.json
do
  python3 -IBS exact/reference/challenge.py "$f"
  python3 -IBS exact/reference/backward.py "$f"
done
```

[edge.json](edge.json) has $p=e_3$ and $q=(0,0,s,1-s)$ for $s=0,1/4,1$. Use any nonempty JSON list of pairs of length-four vectors with exact integer or quoted rational coordinates. All vectors are nonnegative and sum to one. The list is the entire family under consideration. The row budget applies to that family jointly. `--emit` selects a zero-based list position after simultaneous construction and verification. Machine JSON goes to standard output. Verification messages go to standard error. The separate `separated.py` command takes two comma-separated vectors.

The price output gives the initial width `N0`, number `d` of varying directed rows, threshold `b` for reaching 190, the chosen width and the actual count `varying`. A null threshold means 190 is unattainable. The list `costs` starts at zero budget and ends at the constant tail. For the input above it reads

```text
195 194 193 192 191 191 191 190
```

At budget six only the two endpoints would give 190. Inserting the quarter point requires 191. Inserting a midpoint instead leaves 190. The generator verifies each upper bound by exact reconstruction. Minimality uses the paper.

## What changes under continuity

In the two exceptional orders of Section 4 the extra unit of budget is controlled by three pairwise disjoint closed intervals. With two available levels and no such triple, a continuous implementation needs a relatively open and closed separation of two specified sets. Uniform continuity and Lipschitz continuity require separation by positive distance. For example, on $[1/4,1]$ in the preceding parametrization the unrestricted price at budget six is 190 and the continuous price is 191.

The minimum oscillation formula in Theorem 6.1 applies at width 190 and budget six in the setting of that section. It measures the largest total variation change of any conditional transition law at common indices. It charges no change in terminal responses. When the relevant separation fails and $D_0>0$, the minimum is $(4+\max(W,2D_0))/48$. For the closed segment above it is $7/48$. Testing all finite subsets cannot decide this continuity question.

## Replay the third suite

```sh
set -eu
python3 -IBS unrestricted/addenda/run.py --quick
python3 -IBS unrestricted/addenda/run.py --all
```

The full command includes the quick checks and may be run by itself. It first verifies the manifest of all three papers, then checks the following and repeats the inventory.

| Claim | Main executable evidence |
| --- | --- |
| Recovery of $q$ from disjoint groups | [Elimination](recover_q.py) and [independent derivation](../static-review/subsets/force.py) |
| The common 191-state table | [Construction](../static-review/first/emit.py), [coefficients](../static-review/first/separated191-axes.json), [direct check](../static-review/first/check191.py) and [samples](separated.py) |
| Prescribed branches | [Finite premises](../route-review/subsets/subset_premises.py), [independent calculation](../route-attack/independent.py), [test sets](witnesses.py) and [construction](prices.py) |
| Oscillation | [Two assignments](../route-attack/continuity/check.py), [jump calculation](../jump-attack/check_jump.py) and [whole tables](check_prices.py) |

The two older suites have separate entry points. The rank arguments, extension to arbitrary real sets and topological part use mathematical proofs. The finite programs test the algebra used in those arguments and exact numerical instances.

## Optional formal checks and typesetting

Use Bash with Lean 4.19.0 on the path and absolute compiled library paths for Mathlib v4.19.0 and its dependencies on `LEAN_PATH`. The [driver](lean/verify.sh) checks 30 named declarations and rejects three false changes. The statements in [Intervals](lean/Intervals.lean), [Jump](lean/Jump.lean) and [Response](lean/Response.lean) take explicit local hypotheses. They do not prove the entire paper in Lean.

The included PDF was built with Tectonic 0.17.0 and a cached bundle.

```sh
set -eu
bash unrestricted/addenda/lean/verify.sh
pdfdir=$(mktemp -d ../switching-typeset-XXXXXX)
SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$pdfdir" unrestricted/addenda/switching.tex
```
