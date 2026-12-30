# How many output laws must change?

**30 December 2026 · Research draft**

[Paper](responses.pdf) · [LaTeX](responses.tex) · [All four papers](../../README.md) · [Prior switching problem](../addenda/switching.pdf)

## The question

The sample and alphabet both have size five. On every ordered input, each stop through eight must be exact and each read probability must be minimal. We fix the complete state distribution after each six-letter word to that of [machine179](../../exact/data/machine179.json). We also require the minimum mean deficit of preparing the last read, $48/15625$. The parameters $p,q$ are probability vectors of length four. Their values determine the entire loss profile on this optimal face.

Use one common transition table from the sixth step to terminal labels for a nonempty family of profiles. Individual branch laws can vary. Count a label once if the conditional output histogram law at that label changes for at least one last input. We allow any finite number of terminal labels. The minimum count equals the first contribution plus eight if $q$ is nonconstant. This holds even when $q$ depends on $p$.

| First contribution | Witness with fixed q | Varying q | Varying q, convex joint set | Sufficient total labels |
|---:|---:|---:|---:|---:|
| 0 | 1 | 2 | 2 | 191 |
| 6 | 2 | 2 | 2 | 194 |
| 8 | 4 | 4 | 3 | 196 |
| 9 | 7 | 8 | 7 | 194 |
| 10 | 11 | 12 | 11 | 193 |
| 11 | 13 | 14 | 13 | 192 |
| 12 | 13 | 14 | 13 | 191 |

The three witness columns give sharp universal bounds on the number of actual parameter pairs needed to force the same price. The final column is a construction bound. For example, on [three profiles](certificates/three9.json) the first cost is nine, even though each pair costs eight. Three more examples have exactly the same pairwise costs and joint costs [ten](certificates/three10.json), [eleven](certificates/three11.json) and [twelve](certificates/three12.json). The worst joint witness [fourteen](certificates/fourteen.json) has price twenty.

Fourteen infima determine the first contribution. They are the minima, or infima in the infinite case, of the sums of coordinates over each nonempty proper subset of the four indices. The entire feasible selection extends to the polytope cut out by these lower bounds. To determine the first cost by optimizing linear objectives over the family requires fourteen one-sided calls in the worst case, or seven ranges, even adaptively. A fixed linear summary of the fourteen extrema that always determines the cost must have rank fourteen. For adaptive scalar linear combinations of those extrema the bounds here are eleven and fourteen.

## Try it

Run from the root of a fresh extraction. Use CPython 3.11 or newer with assertions and the standard library. The commands create an output directory **beside** the extracted tree. Keep the tree unchanged for the inventory check.

```sh
set -eu
v=unrestricted/variation
c=$v/certificates
out=$(mktemp -d ../responses-example-XXXXXX)
python3 -IBS "$v/run.py" --inventory
python3 -IBS "$v/envelope.py" "$c/fourteen.json" --certificate >"$out/proof.json"
python3 -IBS "$v/check.py" "$c/fourteen.json" "$out/proof.json"
python3 -IBS "$v/envelope.py" "$c/three9.json" --check "$c/three9-proof.json"
python3 -IBS "$v/machines.py" "$c/edge6.json" --check "$c/edge6-proof.json" --emit 1 >"$out/ordinary.json"
python3 -IBS "$v/stable.py" "$c/edge6.json" --check "$c/edge6-proof.json" --emit 1 >"$out/regular.json"
printf '%s\n' "$out"
```

The first verification prints a price of twenty. The second reports nine. The two example machines have terminal width 194 and price six on the given pair. Their maximum ratios of output to input total variation on that pair are respectively $2/3$ and $16/27$. Both achieve the same preparation objective.

Each input file is a nonempty JSON array of records `[p,q]`. Each vector contains four nonnegative integers or exact rational strings of sum one. Decimal JSON numbers are rejected. Label numbering and the argument of `--emit` start at zero. With this option the machine is written to standard output, and verification messages go to standard error. Without this option both constructors check and decode every supplied profile. They check equality of transitions and count changes of the conditional laws on the full supplied set in either mode.

## Replay the proof checks

```sh
set -eu
python3 -IBS unrestricted/variation/run.py --all
```

The `--quick` option checks the input files, prices, negative controls and small demonstrations. The default `--all` includes the finite proof calculations, full decoding for the 27 examples, and a sampled decoding check of the regular selection. The `--extended` option also regenerates an independent proof for the eleven-point bound and decodes all 920 machines in a separate 128-family stress set. No LP software or network access is required.

| Part of the argument | Computation |
|---|---|
| Necessary conditions on the optimal face | [premises.py](premises.py) uses 57,799 equalities of rank 9,024 after 28,318 exposed zeros. At the seventh stop the relaxation uses the necessary aggregate probability of skipping. |
| Construction and regularity | [affine.py](affine.py) checks identities on 13 affine basis points for each of 16 choices, over 1,070 history groups. [slopes.py](slopes.py) checks 30,132 choices of slopes. [regular_test.py](regular_test.py) compares 3,733 pairs. |
| Price certificate | [envelope.py](envelope.py) uses exact simplex pivots and rational certificates. [check.py](check.py) imports no generator code. It substitutes the original points directly and evaluates affine separators on the zero vector and basis vectors. [controls.py](controls.py) checks rejection of 750 corrupt inputs or certificates by both verifiers. |
| Two-point formulas | [pair/certificate.py](pair/certificate.py) projects the two-profile system and checks 384 dominance certificates. [stress.py](stress.py) compares all 19,386 unordered pairs within the six simplex grids and tests 480 further families. |
| Projection on extrema | [finite/projection.py](finite/projection.py) checks the necessity of 213 [rows](halfspaces.txt) and four reverse eliminations. The `--normal` form checks sufficiency with the stronger upper bound of one on the scaled lower edge bounds. |
| Witnesses | [finite/audit.py](finite/audit.py) checks 876 [integer contradictions](finite/proofs.json) and covers without a symmetry quotient. [finite/generate.py](finite/generate.py) regenerates the contradictions. [eleven.py](eleven.py) independently verifies 1,826 contradictions for the eleven-point upper bound. [directions.py](directions.py) and [open_caps.py](open_caps.py) test strict lower examples. |
| Access to the family | [information.py](information.py) and [adaptive.py](adaptive.py) check attainable data, perturbation margins, ranks and the first-step obstruction. |
| Output | [fixtures.py](fixtures.py) reproduces 27 inputs and certificates. It checks every single deletion in designated sharp examples. With `--models` it decodes 179 actual machines across the examples. The number 179 in this count is independent of the width of any machine. |

For the ordinary selection, the uniform upper bound on the ratio of output to input total variation is $8/9$. The [regular selection](regular.py) gives $2/3$ without increasing price or width. The sharp worst case for first cost six, when preparations are free, is $16/27$. The universal best constant in general remains between $16/27$ and $2/3$. The input metric is the larger of the two parameter distances. The output metric takes the maximum over terminal labels and last inputs. These constants concern probability laws and do not estimate implementation time.

## Lean and typesetting

With Bash, Lean 4.19.0 and absolute compiled paths for Mathlib v4.19.0 and its dependencies on `LEAN_PATH`, the [formal-check driver](lean/verify.sh) verifies 55 named declarations in seven files, checks their axiom dependencies and rejects nine false changes. Its scope is the interval and shift geometry, parts of the six-cost condition, finite compression and disjoint caps, the dual sign criterion, kernel identities and the scalar cycle bound. The complete reduction of the sampler and the finite projection and enumeration are outside Lean.

The PDF uses Tectonic 0.17.0 with a previously cached bundle. Its command below is offline.

```sh
set -eu
bash unrestricted/variation/lean/verify.sh
pdfdir=$(mktemp -d ../responses-typeset-XXXXXX)
SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$pdfdir" unrestricted/variation/responses.tex
```
