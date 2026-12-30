# Common transition tables for exact online sampling

**30 December 2026 · Two research drafts**

[Changing the terminal law](frontier.pdf) · [source](frontier.tex) · [Common transitions](common.pdf) · [source](common.tex) · [Reading order](../../README.md)

## What is fixed

Use the alphabet of five symbols and sample five positions. The law of the stored state after each six-letter word agrees with [the read-optimal example](../../exact/data/machine179.json). Every stop through eight requires the exact histogram distribution and minimum probability of reading the new input. The uniform mean deficit in preparation for the final read is minimized at $48/15625$. The largest deficit is then $17/252$.

The optimal loss profiles have parameters $p,q$, each a probability vector on symbols 1 through 4. Share a single stochastic transition table from the sixth layer to the seventh across a specified family of profiles. The width counts terminal labels retained on continuing after symbol seven. The price counts labels on which the distribution of the final answer for some last input varies across the family. We observe the answer after summing over the decision to read or skip.

| Profiles and constraints | Width cap | Minimum price |
|---|---:|---:|
| All $p,q$, free branch outputs | 186 or less | Infeasible |
| All $p,q$, free branch outputs | 187–189 | 21 |
| All $p,q$, free branch outputs | At least 190 | 20 |
| All $p$, one fixed $q$, free branch outputs | 187–189 | 14 |
| All $p$, one fixed $q$, free branch outputs | At least 190 | 12 |

For just one profile the [individual width](../terminal-exact/terminal.pdf) is 185 or 186. If all conditional branch outputs of **uniform190** are prescribed, even one profile needs 190 labels. The curve in the first of the two new papers is specific to those prescribed outputs. It does not give a lower bound for arbitrary free branch outputs.

## Generate a machine

Run the following examples from the root of the extracted archive. Use CPython 3.11 or newer with assertions. Output files go into a fresh sibling directory. The programs use exact arithmetic. Each emitter checks the generated JSON against both bundled validation routines before returning it.

```sh
set -eu
out=$(mktemp -d ../examples-XXXXXX)
p=1/10,1/5,3/10,2/5
q=1/13,2/13,3/13,7/13
python3 -IBS unrestricted/common/tables.py
python3 -IBS unrestricted/common/tables.py --emit short187 "$p" "$q" > "$out/short187.json"
python3 -IBS unrestricted/common/tables.py --emit wide190 "$p" "$q" > "$out/wide190.json"
```

The two machines use 187 and 190 terminal labels. Their SHA-256 digests begin with `d459aa632181057c` and `71fd3a1d2ba6df44`. Replace the table name with any entry below. These are attained values for the named tables. Individual columns need not be optimal simultaneously.

| Table | Width | Vary $p$ | Vary $q$ | Union | $L_p$ | $L_q$ | $L$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| static187 | 187 | 21 | 8 | 21 | 1 | 6/25 | 1 |
| smooth14 | 187 | 14 | 8 | 21 | 2/3 | 3/118 | 2/3 |
| smooth18 | 187 | 18 | 8 | 21 | 2/3 | 1/50 | 2/3 |
| short187 | 187 | 14 | 8 | 21 | 2/3 | 3/122 | 2/3 |
| middle188 | 188 | 14 | 8 | 21 | 11/18 | 3/130 | 11/18 |
| middle189 | 189 | 14 | 8 | 21 | 11/18 | 3/130 | 11/18 |
| pure188 | 188 | 14 | 8 | 22 | 1 | 1/44 | 1 |
| pure189 | 189 | 14 | 8 | 22 | 1 | 3/134 | 1 |
| wide190 | 190 | 12 | 8 | 20 | 3/10 | 3/130 | 3/10 |
| uniform190 | 190 | 12 | 8 | 20 | 3/10 | 7/65 | 3/10 |
| separated190 | 190 | 12 | 8 | 20 | 3/10 | 16/65 | 3/10 |

Distances on $p$ and $q$ use total variation. On the product use their maximum. Output distance is the largest total variation over labels and last inputs. For an affine table the unit ball of a single zero-sum increment is the convex hull of transfers between pairs of distinct vertices. Each pair of transfers is feasible simultaneously between two points of the product. [The table program](tables.py) therefore computes the joint constant by maximizing over pairs of transfers. It adds the contributions of reading and skipping at each output first.

With no price restriction the smallest possible $L_q$ is $1/50$. With fourteen changing responses on a fixed-$q$ slice and full price 21 the minimum is $3/122$ at width 187 and $3/130$ at widths 188 and 189. At width 189 allowing price 22 reduces this to $3/134$. A lower bound for sensitivity in one coordinate need not be sharp for the joint constant.

## Compare two specifications

[The example](single.json) has two different first parameters and the same second parameter. Supply a nonempty JSON list of `[p,q]` pairs. Each vector has four nonnegative coordinates of sum one. Use integers or rational strings. Indices start at zero.

```sh
set -eu
out=$(mktemp -d ../choice-XXXXXX)
file=unrestricted/common/single.json
python3 -IBS unrestricted/variation/envelope.py "$file" --certificate > "$out/price.json"
python3 -IBS unrestricted/common/choice.py "$file" --check "$out/price.json"
python3 -IBS unrestricted/common/choice.py "$file" --emit 0 > "$out/free.json"
python3 -IBS unrestricted/common/choice.py "$file" --prescribed 190
python3 -IBS unrestricted/common/choice.py "$file" --prescribed 191
python3 -IBS unrestricted/common/choice.py "$file" --prescribed 194 --emit 0 > "$out/fixed.json"
```

The free selector realizes price 8 with 191 labels. It minimizes price without a width cap. It makes no claim that 191 is the least possible width at this price. Prescribe the branch outputs of **uniform190** and the prices at caps 190, 191 and 194 become 12, 11 and 8. The prescribed mode verifies equality on all branches, including the hidden parts of the response.

For this second problem, if $p$ varies let $g$ count the indices $i$ for which every pair $ij$ satisfies
$$\inf(p_i+p_j)+\inf p_k+\inf p_l\geq 1/4,$$
where $k,l$ are the remaining indices. Each infimum is taken separately. The price at width cap $N\geq190$ is $\max(12-g,202-N)+8\epsilon$, with $\epsilon=1$ if $q$ varies and zero otherwise. For constant $p$ the price is $8\epsilon$. The mathematics allows infinite and nonclosed families. The program accepts finite lists.

## What the checks cover

Use the [top-level instructions](../../README.md) to check the inventory and run the suites. The quick mode of [run.py](run.py) has seven jobs and three examples. Full mode has 50 jobs and fifteen examples with expected byte digests. Both modes reject 46 deliberate errors. Full mode tests each selector on 126 families with 3,407 index pairs and decodes 892 machines per selector. Some inputs are repeated by design.

* [The width budget](budget.py), [the eleven forms](../read187/blind.py) and [the boundary cases](../read190/budget.py) check finite parts of the lower bounds. [The support audit](../read190/support.py) distinguishes local contributions from the complete signed coordinates.
* [The moment check](moment.py) verifies the ranks and positive relation used to recover read probabilities. [The prescribed replay](curve.py) checks eligible subsets, fixed transitions and costs. [The two thresholds](spread.py) and [the interval test](one_good.py) have separate checks.
* [The six-history tests](../read14/face.py), [the triangle](triangle.py), [the support counts](../read14/extra/width187.py) and [the exact tables](../read14/extra/tables.py) verify inputs of the sensitivity proofs. [The affine replay](sensitivity_check.py) checks rational axis data. Finite tests alone do not prove an assertion for all realizations.

## Optional Lean checks and typesetting

Use Lean 4.19.0 with absolute paths on `LEAN_PATH` to the compiled Mathlib v4.19.0 and its dependencies. The [driver](lean/verify.sh) checks 82 named declarations in twelve files and rejects 25 incorrect variants. The proofs cover selected linear, geometric and counting implications under explicit hypotheses. Translating the sampler into the rank inequalities and verifying the finite data from first principles remain outside the Lean development.

With Bash, `shasum` and Tectonic 0.17.0 with its cached bundle, run the following from the root of the archive.

```sh
set -eu
bash unrestricted/common/lean/verify.sh
pdfdir=$(mktemp -d ../common-typeset-XXXXXX)
SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$pdfdir" unrestricted/common/frontier.tex
SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$pdfdir" unrestricted/common/common.tex
```
