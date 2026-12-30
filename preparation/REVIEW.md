# Proof and replay map

These notes review the preparation problem. The checks include separate derivations and counterexample searches by AI reviewers. They do not constitute external peer review. The underlying publications and licenses are listed in [SOURCES.md](SOURCES.md).

## Which optimization is being solved?

A word and a stop are fixed independently of the sampler's random choices. At every stop and on every word the law of the answer and the minimum read probability are required. The extra cost is the probability mass of preparation missed relative to a sampler knowing the full past. Commitment is to the old part of the output before inspection of the incoming symbol. A skip does not see that symbol. Time is public. All private information surviving a boundary counts toward the next layer.

* **Sections 1–4.** For one chosen word, optimize its preparation over policies still correct everywhere. At five symbols, two six-letter pasts with equal counts can have different prices. The same minimum holds for cumulative loss because the construction can begin with zero earlier loss. One policy simultaneously attains every such minimum for $K\ge4$. For $K=3$ each initial permutation has six exceptional pairs. The local efficient set is a union of three triangles. A fixed target word, a simultaneous optimum and a minimum worst loss are different requirements.
* **Sections 5–7.** Bound the dimension of differences of final loss vectors for pasts with equal counts. The weighted formula and the equality classification use the paper's assumptions on the input distribution. A rank budget here concerns the function of the input. It does not impose a storage budget. The dimensions for signed linear realizations also differ from the number of stochastic states.
* **Section 8.** The submeasure argument uses a common packet created by an earlier skip. Equality constructions under a packet constraint need not continue an arbitrary prescribed distribution of private states.
* **Sections 9–10.** Retain all distributions $\mu_w$ of the private state of the 179-state machine at length six. Allow arbitrary later memory. The minimum uniform mean and peak are attained together. The product of simplices describes all optimal *loss profiles*, with at least one construction for each. Many implementations can share a profile.
* **Section 11.** Require the explicit joint response after each individual branch, with its mass, and the same optimal mean. The minimum terminal width is now exactly $197+\max(0,d-r)$ for a nonempty family, with $d$ the number of varying distinguished responses and $r$ the maximum number of variable transition rows. A single point needs 197, as does the whole family without any regression against D when using one common transition table. All profiles together with a common table need 201. This theorem concerns a smaller feasible set than the one in Section 9.

## Numerical certificates

Run [the offline commands](README.md) from a clean copy. All selected files are checked against `SHA256SUMS`. The manifest checks consistency within a copy. Use the external digest of the archive to identify the copy. A second run of the same script is a portability check, not an independent proof.

| Claim | Main reproduction | Independent test or remaining step |
|---|---|---|
| Analytic envelope, ternary, order | `review-checks/`, `exact/profiles.py`, `exact/ranks.py` | `independent/`, `adversary/`, `geometry-review/` and `order-review/` test instances and algebra. The paper proves the general results. |
| 142 attained profiles | `exact/all_five.py` and `exact/all_profiles.py` | Original forward and backward verifiers, `exact/model.py` and separate integer propagation in `exact/integer.py`. The latter also reads the recorded digests. |
| 110 smaller variants | `exact/compact.py` | `paper-review/finite.py` supplies a separate terminal construction. Width is the largest layer. |
| Fixed prefixes | `exact/fixed.py`, `constrained/candidate181.py`, `constrained/improve.py`, `constrained/tables.py` | `paper-review/candidate_check.py`, `paper-review/dual.py`, `paper-review/packet.py`, `paper-review/blind-packet.py`. The 181-label construction for the final optimum incurs earlier loss. |
| Free terminal memory at fixed $\mu_w$ | `constrained/wide.py` reconstructs the constraints, checks the symmetry quotient, rational dual inequalities and a primal witness | `paper-review/independent_wide.py`. The reduction from randomized policies to the relaxation is a mathematical argument. |
| Optimal profiles | `constrained/face_check.py` and `constrained/product.py` check zero variables, elimination, inequalities and 16 endpoints | `paper-review/face_verify.py`, `blind-rigidity.py`, `blind-optima.py` and `law-audit.py`. A smaller exposed set alone would not prove the full dimension bound. |
| Affine choices, worst increase | `constrained/section.py` and `constrained/dominance.py` | `paper-review/mix-audit.py` and `paper-review/section-audit.py`. The terminal and branch minima admit common minimizing symbols. No path multiplies two variable factors. |
| Responses preserved | `constrained/branch_rank.py`, `constrained/routing.py`, `constrained/support_floor.py` | In `paper-review/` see `rank-strata.py`, `fixed-rank.py`, `label-audit.py`, `route-audit.py` and `family-price.py`. The last three check the finite premises of the short proof including the boundary cases. |
| Residual matrix | `constrained/separation.py` reproduces the block and its integer dual inside Lean. `constrained/covers.py` checks both covers and the refined lower bound with total demand 224 and maximum contribution 36. | See the separate set-pair argument in the proof of Proposition 11.7. `paper-review/rank-certificate.py` reconstructs the entries independently and enumerates maximal rectangles and covers. |

## Formal proof boundary

Lean 4.19.0 with Mathlib checks 79 named results. See [the complete axiom log](logs/verify4.log).

* `Envelope.lean`, `Triangles.lean` and `Order.lean` prove projected counting, stability, the six-budget reduction, triangle geometry, weighted costs and an inequality given orthonormal kernel vectors.
* `Continuation.lean` and `Affine.lean` prove finite duality, equality implications, scalar bounds, affine interpolation and non-regression under stated hypotheses.
* `Separation.lean` proves a general support obstruction at ordinary rank. For the concrete integer block of twelve by twenty-five it proves ordinary rank 11 and nonnegative rank 12 over any linearly ordered field. It also proves the lower bound after positive row rescaling. The finite computations use kernel reduction. The right inverse gives 60 times identity after integer scaling.

The checker requires an exact list of axiom reports, allowing only `propext`, `Classical.choice` and `Quot.sound`. It must reject the three deliberate changes to a multiplier, a cap and the integer scale. These expected errors appear at the end of the log.

The full sampling argument is not formalized end to end. In particular the conversion of arbitrary policies, the existence of an orthonormal basis, equality classification at the rank bound, links to the JSON, support counts and the terminal lower bound outside the small matrix still require the manuscript and exact calculations. No physical timing or PostgreSQL performance claim follows.

## Recorded runs

The archive includes [all profiles](logs/all-profiles1.log), [the comparison across CPython versions](logs/all-profiles-match.log), [compact variants](logs/compact-match.log), [the vertex checks](logs/prod1.log), [label separation](logs/labcheck1.log), [transition counts](logs/routecheck2.log) and [covers](logs/covcheck2.log). Historical logs may show an intermediate construction or a subset of the checks. The current suite and the paper specify the final statements.
