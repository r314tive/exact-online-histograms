# How many equations of bounded degree define a set on a simplex?

**30 December 2026 · Research draft**

[Paper](equations.pdf) · [LaTeX source](equations.tex) · [Lean guide](LEAN.md) · [Related work](PRIOR.md) · [Rights and sources](RIGHTS.md)

Fix a real simplex of dimension n and a bound D on **total** degree. The target set is known. Its replacement equations can be any real polynomials of that degree bound. The empty list defines the entire simplex.

For positive n and D the largest minimum number of equations is **n + 1** when both parameters are at least two and n + D is at least six. It is **n** in all other cases. Rational interior points suffice for every sharp n + 1 example. Section 10 identifies the first degree at which products of the vanishing polynomials can certify that the complex projective zeros are precisely the marked points, all simple. The same product ranks at all degrees can coexist with different answers to the real question.

The classification is a mathematical argument in the paper. Its finite checks, the formal theorem and the previously known parts of the argument are distinguished below. No bibliographic priority is asserted.

## Reproduce the calculations

Use a fresh extraction. From its root, with CPython 3.11 or 3.14 and the standard library, run

```sh
python3 -IBS inventory.py
python3 -IBS run.py
```

The first command validates all files against the included SHA-256 manifest. The second runs 21 jobs, combining the three options below. Each failing job stops the run and returns an error. No downloads, Python packages, optimizers or external search programs are required. Enabled assertions are necessary.

| Option for run.py | Jobs | What it checks |
|---|---:|---|
| `--arithmetic` | 17 | Grid identities, strict inequalities, example ranks, profiles of defects and the complete proper-subset calculation |
| `--examples` | 2 | Generate 17 ordinary and 4 larger instances, regenerate just their points, check them independently and reject altered inputs |
| `--sampling` | 2 | Certify the 188-state family over a continuous parameter region by vertices and by coefficient identities |

The [Lean verification](LEAN.md) is a separate command requiring a built Mathlib environment. Tectonic can rebuild both papers from the included sources. The PDF files are provided so neither TeX nor Lean is needed to read the work.

## Make and verify a rational example

```sh
python3 -IBS examples.py 3 3 --signed | python3 -IBS verify_example.py
python3 -IBS examples.py 4 2 | python3 -IBS verify_example.py
python3 -IBS examples.py 2 4 --grid-variant | python3 -IBS verify_example.py
python3 -IBS examples.py 5 2 --points-only
```

[examples.py](examples.py) takes n and D in the n + 1 regime. It emits one JSON object. Barycentric coordinates are canonical rational strings. In the first n coordinates apply the indicated affine chart, with the same scale and shift on each axis. A term of a polynomial is a pair consisting of a nonzero signed integer string and its list of nonnegative exponents. Each polynomial has primitive integer coefficients. Any basis of this kernel defines the same set. The prime used in constructing some ordered grids and the rank test prime serve different purposes.

* At (3,3) the default grid uses the positive root 2. Use `--signed` for the grid with positive root 1 from the Lean theorem and Section 13.
* At (2,4) the default is the example on a grid and a line. The variant uses a Cartesian grid. At degree five the variant uses two types of axes.
* At (4,2) the example is the deformation on five lines. For n at least five the quadratic uses the five-cycle.
* The option `--points-only` skips the dense kernel calculation and omits the polynomials. Its output is intended for inspecting the nodes. The independent rank checker requires a full instance.

[verify_example.py](verify_example.py) reads standard input or one file. It reconstructs the node set by family, checks the chart, exact vanishing, the rank of the evaluation map and independence of the equations. It checks all product ranks from D through n(D − 1) − 1 using sparse modular elimination. A nonzero minor modulo a suitable prime gives the requisite lower bound over the rationals. The opposite bounds follow from the dimension formula in Section 10. For the signed sixteen the defect sequence is 0, 3, 0. The sign and path arguments establishing the real lower bound are in the paper.

The number of nodes is binomial(n + D, n) − n − 1. Dense kernel construction and the final product ranks can become very large. Only finitely many instances are exercised. Exhausting the checker's list of primes is inconclusive.

## Removing points from the signed grid

The [sixteen nodes](sampling/sixteen.json) need four cubics. Every proper subset can be defined by at most three on a fixed compact domain. Every single deletion needs exactly three in the simplex. This is minimality under inclusion. The smallest possible cardinality over other configurations is a separate problem.

The 65,535 proper subsets consist of the empty set, 65,082 small projections, 188 eight-cell tests and 264 cases handled by [92 explicit representatives](orbits/witnesses.json). The three calculations share that data. They reconstruct the classifications and check the witnesses rather than trusting a search log.

| Program | Elimination and real-root test |
|---|---|
| [orbits/all.py](orbits/all.py) with [verify.py](orbits/verify.py) | Sylvester determinants, sign certificates on rational intervals and exact univariate gcds |
| [subsets.py](subsets.py) | Norm in a cubic quotient, interpolation and Sturm sequences |
| [orbits/independent13.py](orbits/independent13.py) | Bézout matrices, Hermite signatures and direct pseudo-division |

For each single deletion the exterior matrix has 45 rows and 10 columns. The last calculation proves rank ten over the integers using a positive Gram determinant. [corners.py](orbits/corners.py) also checks the orbit counts. The finite calculations are distinct from the formal proof of the obstruction for the complete set.

## Sampling application

[Section 12](equations.pdf) gives a concrete case of the [companion paper](companion/joint.pdf) ([source](companion/joint.tex)). For a fixed table of transitions, the number of final labels whose observed laws vary with p is 14 on exactly the sixteen marked values of q and 18 elsewhere. Across both parameters 21 labels move. Observed laws are affine in p and have total degree at most three in q. Here 188 is the number of reachable terminal labels, and 179 is the fixed size after six letters.

```sh
python3 -IBS sampling/signed.py
python3 -IBS sampling/signed.py --emit 0,1,0,0 3/16,3/16,3/16,7/16 > marked-machine.json
python3 -IBS sampling/signed.py --emit 0,1,0,0 1/4,1/4,1/4,1/4 > other-machine.json
```

The JSON file lists a kernel basis in the order (−g₁, −g₂, h, −g₃). For the coefficients of the actual sampler use (g₁, g₂, g₃, h) divided by 32,768 as in Section 12.1. Both bases have the same common zeros.

Each export is checked before it is written. The first value of q is the transformed origin. The second is a nonmember. The four input coordinates in each argument are nonnegative rationals summing to one. The machine format is the one used for the published [179-state solution](sampling/machine179.json).

The [builder](sampling/signed.py) and [integer replay](sampling/integer.py) test all 64 vertices obtained by freeing two scalar coefficients. They check exact laws over all words, minimal reads, the first two preparation deficits, the entire final profile, mean 48/15625, peak 17/252 and 13,160 simultaneous nonempty intersections of sets of minimizers. This last test allows the affinity argument between vertices. Five corruptions must be rejected. The [second reader](sampling/coefficients.py) compares coefficients directly against hypergeometric formulas. It also recovers the 62, 23, 15, 27 and 13,033 pairs with one through five common minimizers. These checks establish feasibility of the displayed family. The general optimality theorems cited by the companion paper have their own hypotheses and proofs.

## Scope of the archive

The archive contains all inputs for these runs. The companion is also available in the preparation series. Its Section 9 describes checks in that larger collection, which is not required for the runs here. It is identified by the SHA-256 of `price-frontiers.zip` in [RIGHTS.md](RIGHTS.md). No dataset or proof in this draft modifies the two earlier Zenodo records.
