# Four papers on the sensitivity of an exact sampler

[Archive guide](../../README.md) · [Lean 4](LEAN.md) · [Previous results](../../SLICES.md) · [Test driver](run.py)

All command blocks on this page start in the directory containing the archive guide. Use CPython 3.11 or newer. Files written inside the extracted tree invalidate its inventory. Machine selectors print JSON on standard output and diagnostics on standard error. Use a new file outside the tree when saving a machine.

## Reading order and hypotheses

The alphabet has five letters. The sampler returns the histogram of a uniform sample of up to five positions and minimizes the probability of reading the next letter at every history. Stops run through length eight. Keep the memory distribution of [machine179](../../exact/data/machine179.json) for every ordered word of length six. Require the optimal mean shortfall of preparation at the last read, 48/15625, and its complete vector of deficits. See [the profile formula](../terminal-exact/terminal.pdf) for the entries that do not vary.

Two probability vectors p and q, each on four symbols, index this family. One table of transitions to the terminal labels must work for the whole family. A new optimization may choose a new table. The seventh-stop answer is free subject to the model. The **price** of a set counts the labels whose observed answer distribution changes on that set for some final input. Combine read and skip mass before measuring a change. We require price 14 on at least one full p-slice at fixed q.

Let Lp and Lq be the worst partial Lipschitz constants of these distributions in total variation. L uses the maximum of the two input distances. We minimize Lp and L under Lq ≤ B. Write d = 75/2 − 3/(4B). With the stronger requirement Lq = B the minimum of Lp stays the same and the minimum of L is max(B, min Lp). The new sharp constructions can keep both earlier deficits zero and the peak at the last step equal to 17/252.

| Width bound | Least B with slice price 14 | Least B if the product price is also at most 21 |
| ---: | ---: | ---: |
| 187 | 3/130 | 3/122 |
| 188 | 1/44 | 3/130 |
| 189 | 3/134 | 3/130 |

The earlier [sensitivity paper](../shorter-q/sensitivity.pdf) gives widths 187 and 189 without the product constraint and width 187 with it. For 188 without it, read that paper through d = 5, then [the algebraic threshold](../shorter-q/endpoint.pdf) and [the last plateau](plateau.pdf) ([source](plateau.tex)). The new proof continues the third arc past the earlier family, reaches the constant (37 − √901)/36, then follows 17/(6d) until d = 119/6. The tail has value 1/7. The same paper compares the four curves at 188 and 189.

[The value of one more state](displaced.pdf) ([source](displaced.tex)) solves both widths with product price at most 21. For (9 + √9105)/8 < d < 1037/72 the 189th label helps. Outside this open interval it brings no strict improvement on the common feasible range. The maximum relative reduction is 1 − 6Z/61, with Z = 3 + 3√22/2. With no product limit the maximum is 7/22 at d = 19/4. These are reductions in the optimal Lp, relative to width 188.

## Get one machine

Use [products.py](products.py) for all six cases above. In each example the arguments after `--emit` are N, B, p and q. Pass comma-separated nonnegative fractions summing to one. The width is an upper bound. In particular a request for 189 with `--price21` may return a width-188 table. Inspect the reported actual size. Without `--exact`, a smaller Lq may be selected.

```sh
set -eu
python3 -IBS unrestricted/stop-seven/products.py --emit 187 3/122 1,0,0,0 0,1,0,0 --price21 --exact
python3 -IBS unrestricted/stop-seven/products.py --emit 188 Bc 1/2,1/6,1/9,2/9 2/5,1/5,1/10,3/10 --exact
python3 -IBS unrestricted/stop-seven/products.py --emit 188 Bm 0,1,0,0 1,0,0,0 --price21 --exact
python3 -IBS unrestricted/stop-seven/products.py --emit 189 9/289 0,1,0,0 0,0,1,0 --price21 --exact
python3 -IBS unrestricted/stop-seven/retain.py --emit 9/289 1/4,1/4,1/4,1/4 1/4,1/4,1/4,1/4
```

All rational caps in the specified ranges are supported. At width 188 the following named caps also allow exact queries at algebraic junctions. The notation d in the second column always denotes 75/2 − 3/(4B). Local subscripts in the papers may differ.

| Name | d | Product limit |
| --- | --- | --- |
| Bstar | (161 + √65521)/44 | none |
| Bb | positive root of 59401d² + 103706d − 7884675 | none |
| Bt | (8531 − 2√916369)/520 | none |
| Bc | (1108 − 8√901)/65 | none |
| Bp | 17D/12 where D = (74 + 2√901)/13 | none |
| Ba | (9 + √9105)/8 | 21 |
| Bm | (97 − 15√22)/2 | 21 |
| Br | 17Z/12 | 21 |

The additional names B5 and B2 select d = 21D/16 and 4D/3 inside the unconstrained plateau. The selector uses exact fractions and one quadratic extension per machine. Each probability is a string. Save the reported radicand m with the JSON whenever an entry is written as `a~b`, which means a + b√m. A zero radicand indicates rational data. The [quadratic decoder](../shorter-q/radical.py) takes the radicand as an argument. [sentries.py](sentries.py) independently verifies the two early deficits from the raw laws. Reading the JSON alone without the accompanying field can lose information.

[retain.py](retain.py) is a second attaining family for the product bound of 21 at width 189 over 3/98 ≤ B ≤ 54/1663. It keeps 165 of the 167 stationary laws of the specified width-188 starting table. At every strict improvement this is best possible, counting laws up to a permutation of labels. It does not minimize the number of transition entries edited.

## Which slices can be certified?

[Recognizing minimum-price slices](joint.pdf) ([source](joint.tex)) studies Lp = 1/7, Lq = B ≥ 9/212 and L = max(1/7,B). There is no product price constraint in this question. Minimum price on each of the four vertices of the q-simplex need not imply minimum price on the interior. Smooth laws can prescribe any nonempty closed set of minimum slices. [closed.py](closed.py) constructs finite zero sets from `--point` arguments.

For total degree at most D in q, the dimension is M = (D+1)(D+2)(D+3)/6. With known minimum points of evaluation rank r, the paper gives conditions for an exact cost of m = M − r further queries. The answer can be a single bit or the full output functions of p on the selected slice. Computation on exact replies is free. This model does not cover statistical queries or finite precision.

[queries.py](queries.py) constructs a rational list of completing nodes. [blocks.py](blocks.py) constructs polynomial machines, including a second machine hidden at the known points. The `--four` option uses up to four basis equations at once. These examples use a sufficient interval from the paper. Neither endpoint of this interval is claimed to be the global upper bound for all degree-D designs.

```sh
set -eu
python3 -IBS unrestricted/stop-seven/queries.py --basis 2 --known 1,0,0,0
python3 -IBS unrestricted/stop-seven/coins.py --budget 9 5 3 3
python3 -IBS unrestricted/stop-seven/blocks.py --emit 189 2 4 1/2,1/6,1/9,2/9 2/5,1/5,1/10,3/10 --known 1,0,0,0 --four
```

With m = 9 and five fair bits, allowing three false negatives and three false positives per 32 strings gives worst cost 3 and worst expected cost 21/8. These are simultaneous optima for the polynomial setting in the paper. [coins.py](coins.py) also checks finite cases by enumeration.

[How many terminal laws depend on both parameters?](spectrum.pdf) ([source](spectrum.tex)) concerns d = 16/3, B = 9/386, Lp = L = 11/20 under product price 21. A single [188-label table](../ref-displaced/spectrum/spectrum188.json.gz) realizes all 42 triples. The two separate counts and the number shared are (14+b, 7+a, a+b), with a in {1,9,10,11,12,13,14} and b in {0,3,4,5,6,7}. If every slice must have minimum price, b = 0. For the [earlier table](split-16-3.json.gz), b = 3 is impossible, irrespective of how its decoder is chosen under the stated constraints. The exclusion uses one word, 0001234.

## What is actually checked?

The driver has 61 jobs. Use `--list` to see each name and its arguments, or `--only` with one or more names. A suffix such as `@plateau` distinguishes a second run with different arguments. The runner resolves paths relative to its own file. All jobs use assertions.

* [newton6.py](newton6.py) interpolates nine rational data sets, checks exact polynomial identities and signs over the full interval and evaluates the algebraic endpoint. Independent finite searches in [high.py](high.py) and [enumerate.py](../ref-plateau-full/enumerate.py) check 6 and 10 allowed configurations. The weakened test admits 27 more. See [the projection checks](../ref-rank-near/rank.py) for the conditional rank counts.
* [check.py](check.py) runs on two earlier constructions with the same final objective. One loses 1/3 at stop seven. The other has zero earlier losses. The former serves as a control for the early-deficit test. The sharp upper bounds use the latter property.
* [edges.py](edges.py) decodes eight endpoints of five segments. [moving21](../moving21/audit.py), [beta19](../beta19/audit.py) and [moving19](../moving19/audit.py) verify the incoming masses, changes of preparation and movement of observed laws for the displaced-centre constructions. [extend.py](extend.py) and the [stationary law check](../ref-rank187/three/verify.py) test the supports and the retained laws.
* [complete.py](complete.py), [budget.py](budget.py) and [products.py](products.py) exercise respectively 30, 33 and 27 parameter choices in the three new cases. Across these runs 548, 601 and 493 machine checks use exact multiplicities for all 3,150 classes. [retain.py](retain.py) adds 126 checks. Each sharp continuum result also uses the proofs in the papers. Selected caps alone would only prove results at those caps.
* [pairs.py](../ref-displaced/spectrum/pairs.py) checks 19 common and 42 varying interpolation witnesses. [The independent construction](../ref-four/direct_upper.py) tests the two tables and their attainable triples. [one_word.py](../ref-four/one_word.py) verifies the support and exhaustion used in the exclusion.
* [samples.py](samples.py) repeats the public commands in subprocesses and decodes the emitted bytes for 36 machines. [mutations.py](mutations.py) requires 37 usage errors and 49 separate rejections, including single mass-preserving changes to read, skip and transition rows. The [Lean guide](LEAN.md) gives the precise formal coverage.

All real-valued claims are mathematical. The programs implement rational profiles, rational B and the named algebraic caps. Available memory and the implementation's limits on very large integers still apply. The slope proofs do not give a computational running-time bound. The width classification assumes the specified six-letter memory law throughout.

## Typesetting

With Tectonic 0.17.0 and the TeX bundle already cached, the following optional block rebuilds the four papers in a fresh neighbouring directory. Another TeX bundle may change the PDF bytes.

```sh
set -eu
pdfdir=$(mktemp -d ../price-pdf.XXXXXXXX)
for paper in displaced plateau joint spectrum
do
  SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$pdfdir" "unrestricted/stop-seven/$paper.tex"
done
```
