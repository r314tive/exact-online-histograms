# Scope of the Lean proofs

[Runner](lean/verify.sh) · [Reading guide](README.md) · [Earlier modules](../shorter-q/LEAN.md)

The twenty source files contain 209 named lemmas. They formalize specific implications used in the four papers. Some implications are stated at more than one level of generality. For example, Budget uses a block size of k + 1 and Bits also treats a general block size. The count is a count of declarations.

## Running the checks

Use Lean 4.19.0, precompiled Mathlib v4.19.0 and its dependencies. Include the compiled libraries in `LEAN_PATH` with absolute paths so they remain visible when the working directory changes. The script requires Bash, grep, sed, cmp, nice, mktemp, shasum and Python 3.11 or newer. From the directory of the main guide run

```sh
bash unrestricted/stop-seven/lean/verify.sh
```

Lean checks every original file with warnings promoted to errors. The review requires one axiom report per declared name. It accepts an empty list or a subset of `propext`, `Quot.sound` and `Classical.choice`. The control phase then edits a temporary copy at one selected line for each of 142 tests. Each modified file must fail at a proof step, and the intended declaration must show an unfinished proof. Syntax and missing-import errors fail the test. The changes exercise sensitivity of the proofs to assumptions and constants. Failure of an existing proof alone does not establish that the edited proposition is false.

| Module | Lemmas | Changes | Content |
| --- | ---: | ---: | --- |
| [Incoming](lean/Incoming.lean) | 10 | 8 | Signs, losses, cancellations and upper bounds on the reciprocal sensitivity. |
| [Contact](lean/Contact.lean) | 13 | 7 | Local conservation and the contribution from the moving pair on the distinguished set. |
| [Rigidity](lean/Rigidity.lean) | 10 | 6 | Consequences of equality for incoming masses and the two drops away from the root. |
| [Threshold](lean/Threshold.lean) | 12 | 4 | Quadratic root, ordered intervals and comparisons with the later pieces. |
| [Away](lean/Away.lean) | 8 | 5 | Exclusion of a second centre and of confinement away from the moving row. |
| [Confined](lean/Confined.lean) | 8 | 6 | Low segment with 21 changing laws and the confinement inequalities. |
| [OtherCentre](lean/OtherCentre.lean) | 10 | 4 | Volume bounds with a displaced centre and the separate effects of the two prices. |
| [Pressure](lean/Pressure.lean) | 12 | 9 | Width-188 pressure on the displaced centre, after clearing denominators. |
| [Junctions](lean/Junctions.lean) | 8 | 4 | The two quadratic junctions and comparisons with the inverse scale. |
| [Nineteen](lean/Nineteen.lean) | 11 | 8 | Width-189 bound and consequences of equality for the output test and the two remaining columns. |
| [Stars](lean/Stars.lean) | 9 | 6 | Integer implications of the rank projections, including reclassification of the non-strict stars. |
| [Wide](lean/Wide.lean) | 11 | 6 | Scalar conditions on two movers up to the excess 5/6. |
| [Targets](lean/Targets.lean) | 9 | 5 | Ordinary and combined incidence bounds after the support reduction. |
| [Gates](lean/Gates.lean) | 12 | 8 | Local estimates for smooth and polynomial changes and observed increments. |
| [Budget](lean/Budget.lean) | 9 | 7 | Integer cost inequalities, boundary cases and examples with six and seven bits. |
| [Local](lean/Local.lean) | 12 | 10 | Threshold for the restricted four-cycle, projected counts and rank at contact. |
| [Prices](lean/Prices.lean) | 12 | 10 | Extremal comparisons for the two widths with and without the cap of 21. |
| [Spectrum](lean/Spectrum.lean) | 11 | 11 | Image of the admissible index pairs, the residual at 0001234 and vertex equalities. |
| [Survival](lean/Survival.lean) | 12 | 11 | Strict excess, signs of the local test, surviving laws and the two substitutions. |
| [Bits](lean/Bits.lean) | 10 | 7 | Ceiling bounds with general block size, explicit short/long lengths and equality conditions. |

## Remaining mathematical steps

The moving-label classification, the projection from the physical tables, the incidence enumeration and interpolation of all coefficients are proved in the papers with separate executable checks. The integer arguments assume the relevant dimension and support inequalities. The ordered-field arguments assume the stated identities and sign conditions. Lean does not infer a local branch formula from the raw machine or certify the Python programs.

In particular, the four-cycle statements in [Local](lean/Local.lean) need the specified support and projection. The argument for the global plateau is in [the paper](plateau.pdf). The lists of attainable joint dependencies in [Spectrum](lean/Spectrum.lean) concern the arithmetic image after the case analysis. Actual attainment uses the transition table and the [decoder checks](../ref-displaced/spectrum/pairs.py). The observation results require the spanning and indistinguishability arguments of [the slice paper](joint.pdf).
