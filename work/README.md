# Working notes and unfinished computations

These notes include successive arguments, tests and exploratory scripts. The table gives the latest working conclusions to check against the proofs. Some earlier notes have weaker bounds. References to old runs or line numbers describe the source revision used at the time. Machine-specific logs and build directories are omitted. No priority claim or formal verification of this classification is made.

## A common denominator for points on a simplex

Fix a dimension $n$ and a total degree bound $D$. Take exactly $N=\binom{n+D}{n}-n-1$ distinct rational points in the interior of the standard simplex. Their common zero set on the **closed** simplex must require $n+1$ equations, even allowing replacement by any real polynomials of total degree at most $D$. Minimize the least positive integer $Q$ for which every barycentric coordinate of every point is an integer multiple of $1/Q$. Write $Q_0=n+D+1$.

| Range | Working result | Derivations |
| --- | --- | --- |
| $n=2$, $D\ge4$ | $Q_0+1$ for 4, 5, 6, 8 and $Q_0$ otherwise | [Plane](ref-plane-den/REVIEW.md) · [small cases](ref-plane-den/SMALL.md) · [second check](ref-plane2/REVIEW.md) |
| $D=3$, $n\ge3$ | $Q_0$ for dimensions 4–10 and 33–48, $Q_0+1$ elsewhere | [Low dimensions](equations/CUBIC-LOW.md) · [middle range](equations/CUBIC-RANGE.md) · [return to the lower bound](ref-cubic-den/RESULT.md) · [from 49](ref-cubic49/REVIEW.md) |
| Even $D\ge4$, $n\ge3$ | $Q_0+1$ | [Lower bound](ref-denom/LOWER-EVEN.md) · [two exchanges](ref-exchange/REVIEW.md) |
| Odd $D\ge5$, $n\ge3$ | $Q_0+1$ for $D=5$ in dimensions 27–54 and $D=7$ in dimensions 56–79. Otherwise $Q_0$ | [General bound](ref-odd15/LOWER.md) · [exceptional intervals](ref-odd7/REVIEW.md) · [audit and correction at 11](ref-odd-window/REVIEW.md) |
| $D=2$, $n\ge5$ | $n+4$ | [Lower bound](ref-denom/LOWER-2.md) · [five-cycle construction](ref-denom/EXACT-2.md) |
| $D=2$, $n=4$ | **Open**. Lower bound 8 and a [construction at 16](ref-smallpentagon/RESULT.md) | [Incidence argument](ref-quadrank/RESULT.ru.md) · [search method](denominators/quadratic/NOTES-01.md) |

## Reusing the search at denominator 8

Use the repository root and CPython 3.11 or later. These examples read the existing data.

```sh
python3 -IBS work/denominators/quadratic/read.py --mask 554703068
(cd work/ref-quadrank && python3 -IBS check.py)
(cd work/ref-smallpentagon && python3 -IBS verify16.py)
python3 -IBS work/ref-cubic-den/verify.py
python3 -IBS work/ref-cubic49/independent.py
python3 -IBS work/ref-cubic49/short.py
(cd work/ref-odd-window && python3 -IBS coverage.py && python3 -IBS windows.py)
```

[screen.txt.gz](denominators/quadratic/screen.txt.gz) holds just the rows beginning with `w ` from [survey10.cpp](denominators/quadratic/survey10.cpp) run with arguments `10 3 6`. The original run used native macOS arm64, Apple Clang 17, C++20 and `-O3`. Each space-separated row contains a 35-bit decimal mask, a tag and integer parameters. See [points.py](denominators/quadratic/points.py) for the node order. In each local 10-bit mask the least significant bit corresponds to the first selected node. The [reader](denominators/quadratic/read.py) checks the digest and row structure. Use `--pending` to print the remaining cases.

| Tag | Representatives | Interpretation |
| --- | ---: | --- |
| F | 24,101 | At least eight in a hyperplane |
| R | 727 | Rank nine, with [systems](ref-quadrank/systems.jsonl) checked separately |
| X | 74,388 | Extra candidate zero on a refined grid |
| L | 161,701 | Three split quadrics, then a pencil on lines |
| P | 52,958 | Two split quadrics, then plane sections |
| H | 470 | Tangencies in the seven-point case |
| U | 2,168 | Unresolved in this pass |

**The screen is not a proof.** L, P and H use floating point. Their rows are hints for an independent exact verifier. A line pencil still needs its fourth equation. Recheck F, R and X as well. A complete proof also needs the orbit enumeration, rejection of corrupted inputs and tests of the closed boundary. For U, 902 cases have at most six on a hyperplane and 1,266 have seven. Match the [earlier list](ref-sevenplane/previous-cases.txt) by mask. The [cyclic candidate](ref-cyclic10/STATUS.md) is numerical. Its optional probes require NumPy.

## Other calculations

The [cardinality question](ref-fewer/RESULT.md) and [degree-two sensitivity estimates](ref-max188/DEGREE2.ru.md) are separate projects. Some sensitivity scripts need files from the preparation supplement alongside the newer calculations. To assemble a fresh sibling directory without changing the sealed file inventories, run the following from the root of a clean checkout.

```sh
python3 -IBS assemble.py ../width-experiment
python3 -IBS ../width-experiment/unrestricted/ref-max188/replay.py
```

The example checks the affine witness. See [the working report](ref-max188/REPORT.ru.md) for what it establishes. Other exploration scripts may create files and depend on optional numerical packages. Keep their output outside the verified packages.
