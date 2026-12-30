# What Lean checks

[Verification script](lean/verify.sh) · [Reading guide](README.md)

The 21 modules have 256 named statements. Each is compiled with warnings treated as errors. The driver requires one axiom report per name and accepts only `propext`, `Quot.sound` and `Classical.choice`, or no axioms. A second pass changes hypotheses and conclusions in temporary copies. Each of the 101 changes must cause a proof failure in its intended declaration. A parser error, a missing module or an unexpected diagnostic fails the run.

This is a set of formal proofs of specific implications. It does not derive all hypotheses from a single Lean definition of an admissible sampler. The original feasibility equations, the sign and rank arguments linking them to the hypotheses, the large incidence tests and the interpolation of the machine certificates also require the manuscripts and their Python checks.

## Replay

Use Lean 4.19.0 with a precompiled Mathlib v4.19.0 and its dependencies on absolute paths in `LEAN_PATH`. The driver uses Bash, shasum, sed, grep, nice and Python 3.11 or newer. From the directory containing the top-level guide run the following command.

```sh
bash unrestricted/shorter-q/lean/verify.sh
```

Neither Lean nor Mathlib is vendored in the ZIP. Logs can be redirected to a file outside the extraction. An expected proof failure in the second pass appears immediately before the corresponding `PASS rejected` line. The final process status must be zero.

## Statements by module

| File | Count | Mathematical scope |
|---|---:|---|
| [Capacity](lean/Capacity.lean) | 18 | Capacity of a terminal label and the arithmetic at widths 187 and 188. |
| [Edits](lean/Edits.lean) | 14 | Two edit budgets, the pooled budget and the piecewise minimum. Includes the activity and cancellation tests. |
| [Event](lean/Event.lean) | 10 | Observed events, their drops and the endpoint bounds. |
| [Hull](lean/Hull.lean) | 6 | Convex hull of feasible integer budget triples and the merge identity. |
| [Incidence](lean/Incidence.lean) | 15 | Kernel evaluation of the small relaxed incidence problem. This is separate from the larger labelled enumeration in refined.py. |
| [Interpolate](lean/Interpolate.lean) | 11 | Common zeros, affine identities, finite interpolation and perturbation. |
| [LocalD](lean/LocalD.lean) | 5 | Scalar exclusion for dependent local stars, including zero pivots. |
| [One](lean/One.lean) | 13 | The first width-188 alternatives and their intersection. |
| [Plateau](lean/Plateau.lean) | 21 | Capacity, transfer, saturation, the flat part at width 187 and the first end of the width-188 curve. |
| [Dual](lean/Dual.lean) | 6 | Event inequalities at width 189 and the limiting constant. |
| [Root](lean/Root.lean) | 13 | Elimination from explicit scalar hypotheses at the first quadratic threshold. |
| [Slope](lean/Slope.lean) | 13 | Last-input observations and necessary inequalities at widths 188 and 189. |
| [Pulse](lean/Pulse.lean) | 7 | Three events and the constraints they impose at equality. |
| [Incoming](lean/Incoming.lean) | 11 | Column sums and the quadratic obstruction from an incoming row. |
| [Absent](lean/Absent.lean) | 11 | Bounds when the projection at a centre is missing. |
| [Compress](lean/Compress.lean) | 13 | Compression of the two movers and strengthened bounds in the smaller range. |
| [Arc](lean/Arc.lean) | 15 | Conic parameter, concavity and the change in the skip formula for label 186. |
| [Penalty](lean/Penalty.lean) | 10 | Signed penalty and cancellation in the two comparison inequalities. |
| [Outer](lean/Outer.lean) | 14 | Third arc, the weight of the fixed position and the contact of the last constructed table. |
| [Extend](lean/Extend.lean) | 18 | Strict bounds for the extension to epsilon below five eighths. |
| [Square](lean/Square.lean) | 12 | Stationary contribution at equality and conditional estimates for a possible next change of regime. |

## A conditional inequality

The lemma `Square.ceiling` assumes that at least one of three particular preparations is at most four, together with the other stated bounds. That disjunction is an explicit hypothesis. The lemma cannot be used to infer that all optimal samplers have the same last contact as the family called `wide`. Likewise, `Square.exceptional` is an integer budget calculation. Identifying which ranks a physical machine attains requires a separate argument. The witness used for the last endpoint in [the paper](endpoint.pdf) does not depend on these two implications.
