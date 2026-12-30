# Four results on a fixed memory law

**30 December 2026 · Research drafts**

[Contents](../../README.md) · [Earlier model](../common/common.pdf) · [Exact width](../terminal-exact/terminal.pdf) · [Formalized implications](LEAN.md)

## The problem

Use five letters and sample five positions. After each of the 15,625 ordered histories of length six the distribution of the stored state is that of [machine179](../../exact/data/machine179.json). Require exact histogram probabilities and minimum reads for every word at every stop through eight. At the final step require the least uniform mean preparation deficit, $48/15625$. The complete loss profiles are indexed by two probability vectors $p,q$ on letters 1 through 4.

One transition table $T$ from the sixth layer to the seventh must work on the whole product of the two simplices. A different point on a trade-off curve may use a different $T$. Width counts reachable terminal labels. The price counts labels on which the observed probability law of the answer changes at some last input. Read and skip contributions to the same output are added before comparing laws.

For the sensitivity problem, require price fourteen on at least one full slice obtained by fixing $q$. Unless indicated, there is no further restriction on the price on the full product. On either simplex use total variation distance. On the product use the larger of the two distances. On the output use the largest total variation over labels and last inputs. Let $L_p,L_q,L$ be the resulting constants with only $p$ varying, only $q$ varying, or both varying. The inequalities in the papers apply to arbitrary response functions satisfying the hypotheses.

## Edit cost

[Editing a transition table](edits.pdf) · [TeX](edits.tex) · [Choose and check a table](coarsen.py)

Start from [static187](../refute180/step186/static187.json), including the labelling. An edit changes a row of joint continuation probabilities. Let $s$ bound the number of edits in the four designated rows $N_i$, and let $b$ bound the number elsewhere. For this problem the price on the selected slice is the objective. Both budgets are nonnegative integers. The minimum is

$$
P(s,b)=
\begin{cases}
\max(19-s,18), & b=0,\\
\max(18-s,17-b,14), & b\ge1.
\end{cases}
$$

With the total budget $s+b\le k$, the minima for $k=0,1,\ldots,7$ are $19,18,17,16,16,15,15,14$. The last value persists. All these witnesses have product price 21. The coarsening check tests all 20 effective budget pairs and all 31 subsets arising across the five starting tables. Full replay decodes the 16 corners of each subset.

## Sensitivity

[Two moving states](rank.pdf) · [TeX](rank.tex) · [Sharp sensitivity bounds](sensitivity.pdf) · [TeX](sensitivity.tex) · [An algebraic threshold](endpoint.pdf) · [TeX](endpoint.tex)

| Width cap | Least $L_q$ | Least $L_q$ with product price 21 | Least $L_p$ at $L_q\le 3/130$ |
|---|---:|---:|---:|
| 187 | $3/130$ | $3/122$ | $4/5$ |
| 188 | $1/44$ | $3/130$ | $2/5$ |
| 189 | $3/134$ | $3/130$ | $1/3$ |

In the last column the product price is unrestricted. Write $B$ for the cap on $L_q$ and set $d=75/2-3/(4B)$. On the intervals below the minimum $f$ of $L_p$ is also the minimum of $L$. Prescribing $L_q=B$ gives the same minimum for $L_p$ and gives $\max(f,B)$ for $L$.

* At width 187 use $4/d$ from $d=5$ to $96/13$. Thereafter use $\max(11/(6(d-4)),23/(6d),2/9)$. The latter formula also applies for product price 21 from $d=7$.
* At width 189 the formula is $\max(9/d-3/2,5/(3d),1/7)$ from $d=4$ onward.
* At width 188 start with $\min(15/(2d)-1,17/d-3)$ for $9/2\le d\le5$. Then use $2/d$ up to $h=(161+\sqrt{65521})/44$. On the next three pieces use $2/D$. The endpoints are given below.

| Interval for $d$ | $D$ |
|---|---|
| $h$ to $2355/232$ | Larger root of $(172D-106d-135)(5d+4D-18)=1944(d+15/2)$ |
| $2355/232$ to $d_b$ | $(191d+2025)/404$ |
| $d_b$ to $d_\star$ | $D_3(d)=(d+64+\sqrt{d^2+16d+4096})/14$ |

Here $d_b=(202\sqrt{11544121}-51853)/59401$ and $d_\star=(8531-2\sqrt{916369})/520$. The final family of tables in this kit loses feasibility at $d_\star$. The lower bound $2/D_3(d)$ continues through $705/52$. The proof does not place the last attainable point of that bound at $d_\star$. For $d>d_b$ the general lower bound is $\max(1/7,\min(2/D_3(d),21/(8d)))$.

These examples retain the stop-seven answers of static187. The model permits other exact stop-seven laws. Every table produced by this kit has zero preparation deficits at the two earlier stops. The fixed memory law after six symbols is essential to the proof.

## Use the selectors

Start in the root of the extracted kit. The commands below print JSON on standard output and diagnostics on standard error. Redirect standard output to a new file outside the extraction to keep a machine.

```sh
set -eu
python3 -IBS unrestricted/shorter-q/coarsen.py --emit 2 1 1,0,0,0 0,1,0,0
python3 -IBS unrestricted/shorter-q/choose.py --emit 187 3/130 1/10,1/5,3/10,2/5 1/4,1/4,1/4,1/4
python3 -IBS unrestricted/shorter-q/choose.py --emit 187 3/122 1,0,0,0 0,0,0,1 --price21
python3 -IBS unrestricted/shorter-q/choose.py --emit 188 Bt 1,0,0,0 1/4,1/4,1/4,1/4 --exact
python3 -IBS unrestricted/shorter-q/choose.py --emit 189 1/7 0,0,1,0 1/8,1/8,1/4,1/2 --exact
```

[choose.py](choose.py) takes the width cap, the bound $B$, then $p$ and $q$. Use four comma-separated rational entries in each vector, summing to one. The option `--exact` requires $L_q=B$. The option `--price21` applies only at width 187. At width 188 the selector stops at the last certified endpoint in this kit. Use a rational cap or the exact names `Bstar`, `Bb`, `Bt` for the caps corresponding to $h,d_b,d_\star$ respectively.

An entry `a~b` in the emitted JSON means $a+b\sqrt{m}$, with rational $a,b$. The common radicand $m$ is printed on standard error. Keep it with that file. Radicand zero denotes rational output. The original rational reader alone cannot interpret the quadratic case. [exact_curve.py](exact_curve.py) constructs these tables and [radical.py](radical.py) checks their arithmetic using integer pairs.

## Replay and review

The [runner](run.py) checks the inventory before and after the suite. No LP solver, external data or search routine is required. The short run covers ten jobs. The full run includes these checks.

* [Inspect](inspect_tables.py) reads 26 tables on 16 corners and three additional profiles each. [Mutation tests](mutate.py) check invalid requests, arithmetic and data changes. [Extremes](extremes.py) checks exact CLI exports and small rational perturbations at the breakpoints.
* [The incidence enumeration](refined.py) keeps the marks and the location of each axis. [An independent implementation](../review-unified/compare.py) compares the full surviving lists, including eight relaxed tests. [The direct comparison](../review-unified/bridge.py) derives a linear identity without assuming a fixed position.
* [The table formulas](formulae.py) check the 57 interpolation nodes of the seven families used for the last three pieces. [The independent audit](../critic-complete/audit.py) also checks two alternative families and two isolated examples. It uses Newton interpolation and exact root counts. [The six event tests](../critic-complete/witness.py) recover the changes of all 22 labels from observed probabilities.
* The full selector run checks 57 parameter choices and decodes 1,033 machines. Each check covers all ordered words through the stated horizon using exact multiplicities. Testing the corners alone would not prove the claimed continuum. The polynomial identities, support checks and common minimizers give the transfer described in the manuscripts.

The [Lean guide](LEAN.md) gives the precise scope. For typesetting use Tectonic 0.17.0 with the TeX bundle already cached. This optional example writes to a new directory beside the extracted kit.

```sh
set -eu
pdfdir=$(mktemp -d ../slice-pdf.XXXXXXXX)
for paper in edits rank sensitivity endpoint
do
  SOURCE_DATE_EPOCH=1798521774 tectonic -C -o "$pdfdir" "unrestricted/shorter-q/$paper.tex"
done
```

This date parameter supports byte comparison with the bundled PDFs in the reference environment. Another TeX bundle can change PDF bytes.
