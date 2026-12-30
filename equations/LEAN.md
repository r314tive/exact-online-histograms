# The formal result for the signed sixteen

[Minimum.lean](lean/Minimum.lean) proves `CubicGrid.minimumRealEquations`. Its target is an `IsLeast` statement over lengths of lists of `MvPolynomial (Fin 3) ℝ`, with the bound `P.totalDegree ≤ 3` on each member. The exact integer is four for the closed simplex and for its relative interior separately. The same theorem checks the list of sixteen distinct interior points. The simplex uses three independent coordinates with fourth coordinate one minus their sum.

[Individual.lean](lean/Individual.lean) proves `CubicGrid.threeIndividual`. The bound `P.degreeOf i ≤ 3` on each variable permits three equations for exactly that set. One has total degree exactly four. This is an upper bound under the changed constraint.

## Replay

The runner expects the executable `lean` from **Lean 4.19.0** and a **Mathlib v4.19.0** build with its dependencies in `LEAN_PATH`. The formal sources are all in this archive. Lean, Mathlib and their build products are external prerequisites. No artifact or project cache from the author is required.

From this directory, in an environment that already provides the dependencies, run

```sh
python3 -IBS lean/verify.py
```

For a built Mathlib checkout without a preconfigured shell, resolve the absolute path of this script first. From the Mathlib root use `lake env python3 -IBS` with that absolute path. The required Mathlib modules include real Archimedean properties, ordered rings and fields, the tactics Linarith, LinearCombination, Ring and NormNum, and multivariate polynomial Degrees and Eval.

The default command compiles all 15 modules in a fresh directory, checks all 84 declared theorems with `#print axioms` and expects 40 targeted changes in disposable copies to be rejected by Lean. It limits acceptable axiom dependencies to `propext`, `Quot.sound` and `Classical.choice`. The checks concern the theorem declarations and their dependencies. Reading their definitions is necessary to assess the intended mathematical statement. The mutation checks distinguish errors at the edited theorem from missing imports, syntax problems or resource failures.

The reduced mode `--positive` omits mutations. The optional `--core` omits the conversion to Mathlib polynomials, the final minimum and the individual-degree theorem. Use the default mode for the complete check.

## Reading order

1. [Contours](lean/Contours.lean) proves the real intermediate-value step. [Roots](lean/Roots.lean) constructs a continuous inverse branch with an explicit modulus. [Directions](lean/Directions.lean) reaches each projective direction in a nonzero value of the four defining functions.
2. [Vertices](lean/Vertices.lean) enumerates the grid. [Kernel](lean/Kernel.lean) computes the space of cubics vanishing on the marked nodes. [ThreeRows](lean/ThreeRows.lean) finds a nonzero vector killed by three coefficient rows. [Four](lean/Four.lean) combines the arguments and pads shorter lists.
3. [Rescale](lean/Rescale.lean), [Simplex](lean/Simplex.lean) and [Interior](lean/Interior.lean) transfer the obstruction to the simplex. The extra real root can be taken in its interior.
4. [Monomials](lean/Monomials.lean), [Ordinary](lean/Ordinary.lean) and [Minimum](lean/Minimum.lean) establish the relation to the usual total-degree definition in both directions. [Fibers](lean/Fibers.lean) and [Individual](lean/Individual.lean) give the changed-degree construction.

The formal proof covers the example with positive root 1. The general classification, the other grids, stability, product ranks, the sampler and the proper-subset enumeration have separate mathematical or finite arguments.
