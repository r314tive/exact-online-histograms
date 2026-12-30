# Independent review and stronger denominator bound

Inputs on this read, 2026-12-30 UTC

- `../equations/DENOMINATOR.md`, SHA256 `35f2bf33f990ba3bb86748bd8ebf4309a0ada4eb5ff05165a9f6401ce18e651f`
- `../equations/BOOLEAN-DENOM.md`, SHA256 `338c0d928977e0e19651e2c156a19e1273a4511bfded33fb7e3b48acd80d82e0`
- `../../equations/equations.tex`, SHA256 `278170ce4e5db8d213b52b98a4fbb9dd993523720f74e5d80b11fcb3bbc5bc64`

**Verdict.** No defect identified in either original claim. The constructions below give **Q_min = n + D + O(1)** uniformly over the sharp range and **Q_min ≤ n + D + 2** except for the three fixed pairs (2,4), (2,5), (4,2). The bound is exact for all even D when n≥3 and n+D≥6, except (4,2). It is exact also for (3,3). The lower bound, as in the draft, concerns rational sets of exactly N = binom(n+D,n)−n−1 distinct interior nodes of the standard simplex, with one common positive integer denominator for all coordinates at all nodes. The equation count is for arbitrary real polynomials of total degree ≤D. There is no assertion about stability of the new examples.

## Line-level audit

- DENOMINATOR 3, 7–9. The sharp range is min(n,D)≥2 and n+D≥6, as in TeX 115–128. Counting by stars and bars is strict already at Q=n+D. For n=2 it reduces to D+1>3, for n≥3 it follows from binom(n+1,2)>n+1. Specify the common denominator over the whole rational set.
- Lines 13–25. The count excludes exactly the n+1 vertices of the index simplex. At a positive ordinary index j one has d_k=(-1)^k binom(j,k), and the telescoping and triangularity arguments in TeX 663–700 do not need the prime. At a negative root all nonzero terms of the indicated coefficient have the same sign. The top term exists if s+j>D. The m=0 case has an empty product.
- Lines 27–32. Both 5-adic estimates are correct, including k=0 for B by (s−2)/3. For k≥1, k−(k+2)/4>0. The words “nonvanishing for all s” should read “nonvanishing for all s with s+j>D”, since the selected nodes vanish. No need for a uniform bound on n for this step.
- Lines 36–55. The endpoint formulas hold even for m=0. The fixed root B has one incident gap of equal maximum, and [0,3] has a larger one. At D=3 reflected ordinary capacities coincide, at D=4 the middle one is smaller, and at D=5 reflection gives equality for [1,2] and [2,3]. For n=2,D=7 the reflected pair is [2,3] and [3,4]. In all ties use continuous one-sided monotone inverse branches including the critical endpoint, with zero right-hand side handled by the constant root. This suffices for TeX 607–622. The perturbation step at TeX 624–633 is not justified by these weak inequalities, as correctly stated. Every outer extension at root zero stays strictly above −1 since every gap maximum is strictly less than D!. For D=3 the fixed root 2 stays below 3 by reflection.
- Lines 57–67. The displayed chart has ample slack. The exceptional fixed configurations only contribute an absolute constant. The conclusion depends on the existence results in TeX 797–844, 898–953 and 1199–1549. I have not independently re-proved the quantitative five-line deformation.
- BOOLEAN-DENOM 3–15. The proposed n+7 argument is valid. In the first-hit case use the same t and lower roots on both paths, including an extra moving coordinate. Then h_19−h_3 = sqrt(1+4ta_1) (−x_2+2x_4−2S_0), so the initial strict ordering cannot persist, even if the radical vanishes. The parenthesis is negative since 9sqrt(2)<13. First hitting along the oriented interval guarantees the necessary upper bound on S_0, irrespective of how low S_0 went. In the other case the largest displayed bound is 3(1+sqrt(2))/2+1+4/3+1<7 since 9sqrt(2)<13 again. There is no need to clip any coordinate or to realize negative t and positive t simultaneously.

## Preferred proof and additional checks

| Claim | Files in this folder |
| --- | --- |
| \(Q_{\min}=n+4\) for \(D=2,n\ge5\) | EXACT-2.md, LOWER-2.md |
| \(Q_{\min}\le n+D+2\) for \(D\ge6,n\ge2\) | CYCLIC.md §§1–2, ONE-UNIT-6.md |
| Same upper bound for \(D=4,5\) and \(n\ge3\) | CYCLIC.md §§1–2, ONE-UNIT-45.md and ONE-UNIT-34.md |
| Same upper bound for \(D=3,n\ge3\) | CYCLIC.md §1 restricted to the first three indices, ONE-UNIT-3.md |
| Matching lower bound for all even \(D\ge4,n\ge3\) | LOWER-EVEN.md |
| Matching lower bound for \((3,3)\), an odd-degree exception | EXACT-33.md |

The three other pairs have fixed rational examples in the existing manuscript. No common-denominator optimum is asserted for those three. For every other sharp pair, the upper bound is at most one unit above the original counting bound. For the coarser uniform additive theorem there is also a short general cutoff at 30 in CYCLIC.md §3. ADDITIVE.md and BOOLEAN-5.md, BOOLEAN-6.md document earlier independent approaches. The later exact Boolean result and ordinary cyclic grids are preferable.

- ONE-UNIT.md, SHA256 b3a54e0aa34a6d9d0533b265d67baaefb27394d531fd62bd54bc8b60bed4486c. Its asymptotic argument is correct. Clarify line 18 that the root-3 branch is used only for the sign of t corresponding to the right gap out of 2. The root-2 branch is the one needed on both signs. The adjacent right gap from 3 can have smaller capacity for \(D\ge8\). For the explicit threshold, replace lines 34–62 by the symmetric first hit of the **whole** displacement \(\delta=S-D=1\) on the branch from 2. This gives a binomial term exactly 1 and removes the slowly diverging product. At the opposite sign \(\delta\ge-7/4\), and the combined error is strictly smaller than the main terms even at \(D=6\). The numerator margin in ONE-UNIT-6.md is \(1069/38400\). For \(D=5\) it is \(2861/304000\) by the separate bound. In either proof the lower bound on \(\binom{D+\delta-1}D\) for \(-1\le\delta\le0\) can be taken as \(-1/(4D)\).
- While comparing the cubic exception with ODD.md, SHA256 3b6450e87e5ce01c71bc96659800b792c53d723bed04c79a3e1dc673b2fd3f1d, I noticed a local sign error at lines 41, 43, 49. Since \(s=D-2i-h\), odd D gives \((-1)^s=-(-1)^h=\varepsilon\), so the term in the derivative is \(+\varepsilon C_s a_3\) and the right side of (2) should be \(-\varepsilon C_{D-2i-h}a_3-\sum_{l\ge4}a_l\). The parity is constant as i varies, so the monotonicity argument survives. I did not perform a full independent review of the separate asymptotic odd-degree proof.

## Reproduction and limits

Run the following command from this folder. The mathematical arguments in the listed files are essential for the universal bounds. The script is an independent finite check of the discrete constructions and key rational inequalities, not a proof over all directions or dimensions.

    nice -n 15 python3 -IBS verify.py

The retained output is verify.log. It includes 11,728 sampled exact special-axis evaluations, both Boolean tables and rank checks, 49 cyclic grids including 203,158 grid points, 26 full-row-rank modular tests, all 64 nodes of (3,4), and the rational margins. The remaining small search programs and their logs are discovery records. In particular a failed signed-edge search in the plane has no implication of impossibility. No network, external systems, repository changes or installations were used. All results are in this persistent folder.
