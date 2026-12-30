# Terminal memory for optimal preparation

**30 December 2026 · Research draft**

[Paper](width.pdf) · [LaTeX source](width.tex) · [Earlier paper](../manuscript/preparation.pdf) · [Combined guide](../README.md)

## Result

Sampling uses five symbols, five draws and arbitrary stopping through time eight. The experiment after each six-letter word is fixed to the complete distribution of [machine179](../exact/data/machine179.json). We allow real probabilities. Every answer is exact and the read rate is minimal on each input at each stop. The last read is prepared when its four old symbols can be chosen before inspecting the final symbol. We require the minimum uniform mean deficit, $48/15625$.

Write $p,q$ for the two four-coordinate probability vectors in Section 1. The ten exceptional values of $p$ are its four vertices and six edge midpoints. The second parameter is arbitrary.

| Quantity | Exceptional $p$ | All other $p$ |
| --- | ---: | ---: |
| Necessary terminal labels | 183 | 184 |
| Constructed terminal labels | 190 | 191 |
| Exact minimum of nonpure labels | 30 | 31 |

The minimum of 148 pure labels considered separately does not add to the other minimum. The obstruction uses the same factorization on all branches. Even at exceptional $p$ the optimal mean cannot be attained with 179 labels. By compactness the best mean at this budget is strictly above $48/15625$ and at most $554/171875$ by [swap179](../constrained/swap179.json). The size of the strict gap is open.

With uniform $p$ and any $q$, no input is worse than for the original machine. At the uniform pair, 33,600 of the $390,625$ eight-letter inputs improve. These are counts with multiplicity. Maximum deficit stays $17/252$.

The original problem of minimum reads alone and the question with other six-letter distributions are distinct. These widths count terminal memory, excluding the clock.

## Reproduce from a fresh extraction

Run from the directory **above** this file, in the same directory as the first paper's `run.py`. Use CPython 3.11 or newer, standard library only. Keep assertions on and generated tables outside this directory.

```sh
set -eu
python3 -IBS unrestricted/run.py --inventory
python3 -IBS unrestricted/run.py --quick
python3 -IBS unrestricted/run.py --all
```

The last command includes the quick checks. It adds independent derivations, reconstructions, mask tests and the two public decoders. Read the exit status. A successful complete run ends with `PASS terminal memory full` and elapsed seconds. The inventory includes both papers and rejects extra files or changed content. The checks run locally without a solver or network access.

## Generate a machine

The two vectors use four nonnegative rational entries summing to one. Coordinates are indexed by the four nonzero symbols in order. The generator verifies each result before writing the JSON to standard output. The diagnostics go to standard error.

```sh
set -eu
out=$(mktemp -d ../terminal-examples-XXXXXX)
p=1/4,1/4,1/4,1/4
q=1/2,1/3,1/9,1/18
python3 -IBS unrestricted/family.py --static --emit "$p" "$q" > "$out/whole.json"
python3 -IBS unrestricted/family.py --static --width 190 --emit 1/2,1/2,0,0 "$q" > "$out/short.json"
python3 -IBS exact/reference/challenge.py "$out/whole.json"
python3 -IBS exact/reference/backward.py "$out/whole.json"
```

| Selection | What stays fixed |
| --- | --- |
| Default | The first two stopping laws and the initial transition. Selects 190 on the exceptional set and 191 elsewhere. |
| `--static` | All transitions for every $p,q$. Width 191. Only the last 20 terminal responses vary. Exactly eight can vary with $q$ at fixed $p$. |
| `--static --width 190` | A separate table for each exceptional $p$, common to all $q$. |
| `--width 191` | The branch laws of the affine191 family. Four middle skip rows may change. |
| `--width 191 --mask 15` | The same individual affine191 branch laws, now with constant transitions and 195 labels. Use a mask from 0 to 15 to fix any subset of the four rows at states 21, 27, 34, 45, in increasing bit order. |

The distinction between 191 and 195 is the choice of branch laws. The two tables achieve the same input cost profiles. With common transitions the number of changing terminal responses cannot be improved below 20 on the full product, or below eight on the full second simplex with fixed $p$. These claims allow arbitrary finite width.

The exceptional set classifies profiles admitting 30 nonpure labels. It does not classify width 190 for arbitrary branch laws. Width 190 at an edge midpoint uses a different branch array from the one at that point in either of the two full affine families.

## Verification map

- [Section 2](refute180/audit.py) rebuilds the constraints, the dual bound and the forced zeros from the two input JSON files. [Profile check](profile_lower.py) relates the degree equations to the cost, and [projection checks](critique30/audit.py) give the support and count premises.
- [Sections 4–5](merge148/more/check183.py) include the 854-branch selection, the extra marks, the separation of edge centers, the 15 surviving parameter tuples and the final identity. [Independent elimination](ind183/independent.py) starts afresh from the two files. [A feasible mixed skip](independent/witness.py) illustrates why the selection cannot just be replaced by all 926 structurally pure branches.
- [Section 6](static191/verify.py) tests the fixed tables at all vertices, the common minimizing inputs and the lifting to all histories. [Second implementation](static-review/direct.py) uses the input table and two serialized files. [Cycle check](static-review/cycle.py) tests all 190 pairs of labels on each directed four-cycle used in the proof. [Direct word counts](audit_machine.py) include the comparison tables.
- [Section 7](vertex_routes.py) verifies the seven independent expressions for each of 14 coordinates in [the exact array](robust-routes.json). [Independent recomputation](route-review/check.py) reads the serialized tables and checks the 190-label constructions and their transition counts. [The stronger obstruction](merge148/obstruction.py) applies at the separate minimum of 148 pure labels on the selected branches.
- [Optional Lean proofs](lean/verify.sh) use Lean 4.19.0 with matching compiled Mathlib and dependency libraries. [Orientation](lean/Orientation.lean) proves the graph count from the incidence inequality. [Saturation](lean/Saturation.lean) proves statements about coordinate minima, exact averages, simultaneous minimizers and strict variation. The two controls deliberately weaken the hypotheses or strengthen the claim. Both must fail before the script succeeds.

The exact finite checks support the proof in the paper. They do not quantify over all real factorizations by enumeration. Lean does not prove that the input machine satisfies all hypotheses of every lemma, the analytical separation argument or the full width theorem.

## Optional Lean and PDF commands

Use Bash with the matching Lean executable on `PATH` and absolute compiled library paths on `LEAN_PATH`. Typesetting uses Tectonic 0.17.0 with cached resources. The PDF is already included.

```sh
set -eu
bash unrestricted/lean/verify.sh
pdfdir=$(mktemp -d ../terminal-typeset-XXXXXX)
SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$pdfdir" unrestricted/width.tex
```
