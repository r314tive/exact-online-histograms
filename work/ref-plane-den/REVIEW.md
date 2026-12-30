# The denominator in the plane

I checked EVEN-PLANE.md as an assertion about **exactly** \(N=\binom{D+2}2-3\) distinct rational interior nodes in the standard closed simplex, requiring three real equations of total degree at most \(D\), with a single common integer denominator over all the nodes. No error found in the asymptotic theorem. The following stronger refinement has a direct proof from **1000** on and a finite exact check below that cutoff. It covers odd degrees as well.

| Degree | Result |
| --- | --- |
| \(D=7\) or \(D\ge9\) | \(Q_{\min}(2,D)=D+3\) |
| \(D=4,5,6,8\) | \(Q_{\min}(2,D)=D+4\) |

In particular the least even threshold for the stated conclusion is **10**. For 6 and 8 the second row uses the previously established upper construction in ../ref-denom/CYCLIC.md §§1–2, restated and checked here in SMALL.md. For 4 and 5 the new elementary examples and their checks are in SMALL.md and verify_quartic.py.

## Review of the given argument

Reviewed ../equations/EVEN-PLANE.md (SHA256 5546b022a6f59184968b74d0d81edacec84edf5347ae6f57d68d8454e57f7561), ../../equations/equations.tex (5aa280e0ddef110f4e52820590a6bcfceed4593a17ec1eeef6020da707b9954a) lines 95–127 and 204–221, and ../ref-denom/REVIEW.md (c07cb4664f5845a39f993ffa50bb45c1f8baaa449a6a413e84c30c86e2dcad11). The count and line test suffice. No assumptions on complex simplicity, stability or openness are needed here.

- Lines 3–9. Replace “omitted vertices” by “omitted lattice points”. At \(Q\le D+2\) there are at most \(\binom{D+1}2<N\) candidates. At \(Q=D+3\) the products \(\prod_i\binom{x_i}{\alpha_i}\), \(|\alpha|=D\), are the cardinal basis since nonzero evaluation forces componentwise domination, hence equality, and their number equals the dimension. The displayed \(F_i\) are exactly \(D-1\) times the omitted cardinals. If \(x=0\), then \(F_2=0\) iff \(z=0\) or \(p(y)=0\), hence the correct list, including the pure vertices. If \(xyz\ne0\) each coordinate is a root. This verifies the full affine zero set. The avoided-line criterion applies to the whole kernel.
- Lines 15–25. The two largest entries are a consecutive cyclic pair in exactly one order unless tied. Thus \(|w|\le\min(1,|r|)\). The sign is correct. The tiling argument works for each parity since \(W_h''(u)=e^u/(e^u-1)^2>0\), and the large-\(|L|\) choice is uniform. Compactness gives a finite subcover of strict inequalities even with the two parities considered separately.
- Lines 27–32. The limiting range for \(i/D,j/D\) is contained in \([0.3543,0.4014]\). Both errors in the logarithms are \(O((1+|h|)^2/D)\), including negative \(h\) by reversing the product. The ratio \(C_s/C_i\) is exponentially small since the last \(0.04D\) steps alone are bounded away from 1.
- Lines 34–45. For a root \(a\), \(p(a+t)=p'(a)t\prod_{l\ne a}(1+t/(a-l))\). The product is bounded in modulus by \(\exp(2H_{D-2}|t|)\). Its derivative is bounded by the same expression times \(2H_{D-2}\) by the product rule. This proves both estimates at \(i\) and \(s\), including the derivative on the little interval. The implicit derivative at either endpoint \(x_0\) is exactly \(z'=w p'(x_0)(D-x_0-s)/(x_0 p'(s))\), exponentially small. The sign of both limits follows from \(y'=-1-z'\). Even if \(r<0\), the strict bracketing of magnitudes at same-sign endpoints suffices. For \(w=0\) the constant branch suffices.
- Lines 49–63. On the box, both nonzero right-side factors are uniformly relatively close to their center values. To avoid any circularity, first use the factored-root bound on \(|t|\le D^{-10}\). It gives derivative modulus at least \(1/(2C_a)\) and inverse range including \([-D^{-10}/(2C_a),D^{-10}/(2C_a)]\). This contains the required \(O(D^{-19})\) interval since \(C_a\le D^6\). The sign of \(t\) has the extra minus from \((-1)^k=-(-1)^b\), since \(p(x)/x=d\) at the base. Both zero target cases are exact.
- Lines 65–71. In fact \(C_b/(k C_{b-3} D^2)=(D-b)(D-b-1)/(D^2 b(b-1)(b-2))\). The monotonicity argument is valid. Even \(b=3,4,5\) suffice, since a monotone sequence of three values with signs \(\ge0,\le0,\ge0\) must have two consecutive zeros. A selected positive value bounds \(-v-t\) strictly away from zero relative to \(db C_{b-3}\max(D^2|r|,|w|)\), so the supplied point is strictly interior. No defect was found concerning the simplex boundary.

The original proof is self-contained asymptotically. The next proof gives an explicit cutoff and avoids the two asymptotic inverse constructions.

## A triangular cell test

Use the cyclic functions in EVEN-PLANE.md, with either parity of \(D\). Write \(m=D-2,\ C_j=\binom mj\). For a nonzero direction with all entries nonzero take their magnitudes \(a_1,a_2,a_3>0\). Consider the cell
\[
 x_i=h_i+e u_i,\qquad u_i\ge0,\quad\sum_i u_i=1,\quad
 e\in\{1,-1\},\quad\sum h_i=D-e,
\]
where \(h_i,h_i+e\in\{0,\ldots,m\}\). The relative signs in its interior are \((-1)^{h_i-h_1}\). At corner \(t\), put \(v=h+e\mathbf e_t\) and \(A_j=v_{j+1}/C_{v_j}\), with cyclic subscripts. Call the corner **strong** if
\[
 a_t/A_t>\sum_{j\ne t} a_j/A_j,
\]
and **weak** under strict reversal. At most one \(A_j\) is zero. Its term is \(+\infty\). Equivalently compare after clearing denominators. If all three comparisons are strict, the requested relative signs match, and the number of strong corners differs from one, the direction is realized.

Indeed normalize \((|F_1|,|F_2|,|F_3|)\) by its sum and truncate all corners at \(u_t=1-\eta\). Every open side \(u_i=0\) maps to the corresponding closed side of the target triangle. The map is defined there even when \(h_i=0\), since then the next component is nonzero. On a truncated corner the normalized map converges uniformly to the straight segment, up to parametrization, joining the normalizations of \(A_t\mathbf e_t+A_j\mathbf e_j\) and \(A_t\mathbf e_t+A_k\mathbf e_k\). This follows by the first-order expansion with coefficients \(A_t,A_j w,A_k(1-w)\) for \(0\le w\le1\). Their sum is bounded below. Thus the boundary loop can be homotoped away from the target to the three chords joined by paths on the three sides. Its winding about the normalized target is \(1\) minus the number of triangles cut off by those chords containing the target. For a direct justification, replace each chord by the two segments to and from its corresponding vertex. The resulting loop traverses the triangle boundary once up to backtracking. The added loops have winding one exactly under the strong comparison. Chords may intersect. If \(A_t=0\) the cut-off triangle is the entire triangle. If a different coefficient vanishes, it is degenerate. Strict comparisons exclude the target from every chord. A nonzero winding forces an interior preimage, as otherwise the loop would extend over the truncated cell in the punctured target plane.

For the pure kernel \(F_i=\prod_{j=0}^{D-1}(x_i-j)/(D-1)!\), use \(m=D-1\) and \(A_j=1/C_{v_j}\). Allow \(h_i\) any root, even if \(h_i+e\) is \(-1\) or \(D\). In that event corner \(i\) maps to its own vertex, the chord contracts to a point and the corner is automatically weak. The interior of every cell used is strictly inside the simplex.

## Analytic proof for every \(D\ge1000\)

### All components at least \(D^{-5}\) after normalization by the largest

Prescribe the parities of \(k_1,k_2,k_3\) by the desired relative signs and \(\sum k_i=D-1\). A simultaneous flip changes the parity of the sum, so exactly one choice works. Among triples of these parities in \([0.255D,0.39D]\) with this sum, minimize
\[
 \sum_i a_i\sum_{0\le l\le k_i,\ l\equiv k_i\pmod2} C_l.
\]
There are admissible triples by rounding near \((D-1)/3\). The minimum is at least two units from either bound. Otherwise the largest and smallest indices differ by more than \(0.08D+2\). In detail if a largest index exceeds \(0.39D-2\), a smallest is at most \(0.305D+1/2\), and if a smallest is below \(0.255D+2\), a largest is at least \(0.3725D-3/2\). Moving two from largest to smallest strictly reduces cost, since throughout the interval \(C_{l+1}/C_l\ge0.608/0.391>1.55\), and \(1.55^{0.08D}>D^5\) at 1000 and increasingly thereafter. Hence every such transfer is available, giving
\[
                 a_i C_{k_i}\le a_j C_{k_j+2}\quad(i\ne j).
\]

Put \(B_i=a_i C_{k_i}/k_{i+1},\ T=\sum B_i\). At corner \(i\) of the positive cell \(h=k,e=1\) the left minus right in the comparison, multiplied by \(k_i+1\), is
\[
                   (D-2)B_i-k_i T-B_{i+1}.
\]
Their sum is \(-2T\), so one corner \(j\) is strictly weak. Now use \(h=k+2\mathbf e_j,e=-1\). Corner \(j\) is the same. For every other corner \(i\) its left term divided by the \(j\)th term on the right is at most
\[
       \frac{k_i}{D-1-k_i}\frac{k_{j+1}}{k_{i+1}}
       \le\frac{0.39^2}{0.609\cdot0.255}<1.
\]
This uses the transfer inequality and \(v_{i+1}\ge k_{i+1}, v_{j+1}\le k_{j+1}\). All three corners are weak, as required.

### A component smaller than \(D^{-5}\)

Rotate cyclically to make this the third magnitude \(c\), with first two \(a,b>0\) and \(\max(a,b)=1\). First take \(c>0\). For positive requested second-to-first ratio use \(K\in\{3,5\}\), for negative use \(K\in\{4,6\}\). Put \(s=D-K\). The thresholds at \(v=(i,K-i,s)\), for \(1\le i<K\), are
\[
    T_{K,i}=\frac{s C_i}{(K-i) C_{K-i}} .
\]
They are strictly increasing in \(i\). The two lists for a given sign are separated multiplicatively by more than \(1+1/(2D)\), as the following explicit entries show (for \(D\ge1000\)).

| \(K\) | Internal list |
| --- | --- |
| 3 | \(1,\ (D-3)^2/2\) |
| 5 | \(6/[(D-3)(D-4)],\ (D-5)/(D-4),\ (D-5)(D-4)/6,\ (D-5)^2(D-3)(D-4)/24\) |
| 4 | \(2/(D-3),\ (D-4)/2,\ (D-4)^2(D-3)/6\) |
| 6 | \(24/[(D-3)(D-4)(D-5)],\ 3(D-6)/[(D-4)(D-5)],\ (D-6)/3,\ (D-6)(D-4)(D-5)/24,\ (D-6)^2(D-3)(D-4)(D-5)/120\) |

For the odd lists the sole near coincidence is \(1\) and \((D-5)/(D-4)\). For the even lists the leading constants at equal powers of \(D\) differ by factors of at least \(3/2\). Replacing factors \(D-j\) by \(D\) costs less than 4% in each entry. Choose one of the two lists so that \(b/a\) lies outside the closed factor-\((1+1/(5D))\) neighborhoods of all its entries. With the additional sentinels \(0,+\infty\) at the ends, choose \(i\in\{0,\ldots,K-1\}\) bracketing \(b/a\) between positions \(i,i+1\). Put \(j=K-i\).

On the edge from \((i,j,s)\) to \((i+1,j-1,s)\), choose the side that gives the requested third sign. Its cell is either \((h,e)=((i+1,j,s),-1)\) or \(((i,j-1,s),1)\). The first two signs agree across this edge, with relative sign \((-1)^{K-1}\), and the third flips. At any internal endpoint \((l,K-l,s)\), the first two comparison terms \(a C_l/(K-l), b C_{K-l}/s\) have ratio \(T_{K,l}/(b/a)\) and maximum at least one. Their difference in modulus exceeds \(1/(6D)\), whereas the third term is at most \(D^{-5}\binom{D-2}4\le1/(24D)\). Thus the second term dominates at the left endpoint and the first at the right. At the third corner, if all coordinates are positive, the third term is at most \(D^{-5}\binom{D-2}5<1\) and one of the first two is at least one. Consequently the negative cell has three weak corners. The positive cell has two strong and one weak. This count includes the edge cases. At \(i=0\) the left endpoint has only the third term infinite, and in the positive cell so does the third corner. At \(j=1\) the right endpoint has only the first term infinite, and in the positive cell so does the third corner. This proves the claim for every nonzero component pattern.

### Two or one nonzero components

Rotate the zero to position three. For \(K,s\) as above, put \(z=s,\ y=K-x\). Reflection and cancellation give
\[
  F_2/F_1=(-1)^{K-1}\frac{s}{y}
               \prod_{l=1}^{s-2}\frac{x+l}{y+l}.
\]
On \(-1<x<K\) its continuous extension in modulus is strictly increasing from zero to infinity. Only integer \(x=i\in\{0,\ldots,K-1\}\) could invalidate a witness, giving magnitudes \(T_{K,i}\) including \(T_{K,0}\). The two lists have no common value. The extra initial entries are \(s/(K C_K)\), strictly smaller than the other list's first internal entry for \(K=5,6\). For \(K=3,4\) they lie strictly between the other list's initial and first internal entries. For \(10\le D<1000\) disjointness is checked exactly by verify_cells.py. A single component is realized at the corresponding omitted lattice point.

## Exact checks below the cutoff

Run from this directory

    nice -n 15 python3 -IBS verify_cells.py
    nice -n 15 python3 -IBS verify_lower.py

The logs are verify_cells.log and verify_lower.log. They are finite proofs over all directions with the arguments here. Approximation only orders successful candidate cuts in the first script. There is no sampling assumption.

**Upper bound for \(10\le D<1000\).** For the two relative sign patterns \((+,+)\) and \((-,+)\) up to cyclic permutation and projective sign, verify_cells.py covers the open positive triangle in the magnitudes by the triangular cell test. Only a subset of cells is needed. A rational polygon is recorded by integral homogeneous vertices. Each successful test contributes three strict linear halfspaces. To remove their intersection, send the part satisfying the first reversed weak inequality to the queue, then the part satisfying the first weak inequality and the second reversed weak one, then the analogous part for the third. The clipping uses exact cross multiplication. All equality faces are included, even singletons. A polygon disjoint from the open positive triangle is discarded exactly when some coordinate vanishes at all its vertices. The loop terminates with all tasks discharged for each degree and both signs. The two-support tests were described above.

**Upper bound for 7 and 9.** Omit the pure vertices and use the pure variant of the cell test. Coordinates now have \(p(t)=\prod_{j=0}^{D-1}(t-j)/(D-1)!\), so \(p'(i)=(-1)^i/\binom{D-1}i\). Exact clipping with the same verifier covers all magnitudes except for the following explicitly allowed closed cones, resolved here.

1. For \(D=7\) the permutations of \((1,1,5)\) and \((1,-9,1)\) up to projective sign suffice for the exceptional points. Take \(x=z=t,y=7-2t\). For ratio 5 use the interval \((0,1/2)\) since \(p(7-2t)-5p(t)\) changes sign at its ends. For ratio \(-9\), \(p(7-2t)+9p(t)\) is \(2541/262144>0\) at \(13/4\) and negative at \(7/2\). The first component is nonzero on each open interval.
2. The remaining cones have directions \((1,-b,c)\) with \(0<b,c\le1/(2D+1)\) up to permutation. Write \(M_i=\max_{[i,i+1]}|p|\) and \(T=-p(-3/2)>0\). We have \(M_1/M_0\le (3/2)/(D-3/2)<D/T\). Indeed the maximum on \([1,2]\) occurs before \(3/2\) since the logarithmic derivative is negative there, and shift by one multiplies the modulus by \((u+1)/(D-1-u)\). The exact \(T\)'s are \(45045/2048,2078505/65536\), respectively. If \(c>M_1/D\), move \(z\) from 1 to 2 with \(t=p(z)/c\le0\) and take \(p(x)=t,p(y)=-bt\) on the exterior branches at 0 and \(D-1\). The sum starts at \(D\), initially decreases since its derivative with respect to \(t\) is \(1-b-(D-1)c>0\), and ends at \(D+1\). Also \(x>-1\) since \(p(-1)=-D\). For \(c\le M_1/D\), take \(0\le t\le T\), \(p(x)=t\) on the right exterior branch, \(p(y)=-bt\) on the left exterior branch, and \(p(z)=ct\) on the first increasing branch from 0. Initially the sum is \(D-1\). Finally \(x=D+1/2,\ y\ge-1/2,\ z>0\), since \(T=-(2D+1)p(-1/2)\). The interior crossing gives the claimed direction.
3. For exactly two nonzero components set \(z=s\) a positive root, \(K=D-s\). Reflection gives signed ratio \((-1)^s\prod_{l=1}^{s-1}(x+l)/(K-x+l)\) on \((-1,K+1)\), away from the simultaneous roots. For positive ratios use \(K=1,3\). The exceptional integer magnitudes are \(\binom{D-1}i/\binom{D-1}{K-i}\) for \(0\le i\le K\). These lists are disjoint for both degrees. For negative ratios use \(K=2\). The missing magnitudes are \(1,\binom{D-1}2\) and its inverse. The value 1 follows from \(s=1\), and the others follow from \(s=0\), where the ratio is \((D-x)/x\) on the negative or opposite outer interval, since \(\binom{D-1}2>D+1\). Single-component directions are immediate.

**Lower bounds for \(4,5,6,8\).** At \(Q=D+3\) enumerate the triples of omitted indices up to coordinate permutation. The cardinal functions form a basis, as shown above. A common coordinate in the supports gives a common line. A further integral point with a coordinate \(-1\) where all three vanish gives an extra common simplex zero. An index dominated componentwise by the maximum of the other two forces a missed direction with only its component zero. These exact filters leave 13, 23, 31 and 46 triples respectively. For each of them verify_lower.py seeks a missed line with one zero component. If its index is W and the two others are U,V, we need only fix one coordinate \(x_j=t\) with \(\max(U_j,V_j)\le t<W_j\). The other coordinates are \(x,D-t-x\), \(-1\le x\le D-t+1\). For each tested rational ratio \(r\ne0\), strip from \(F_V-rF_U\) every factor at a root of either component. The zero polynomial is treated as attainable. Test the rest for real zeros on the closed interval by Sturm's theorem. For each eliminated triple the log gives the missed direction by the zero index \(h\) (zero based), U at \(h+1\) and V at \(h+2\) cyclically.

Only two degree-eight triples survive. Write \(P(t)=\prod_{j=0}^6(t-j)\). Up to coordinate permutation, scaling and ordering of the functions they are
\[
 F=(P(x)y,P(y)z,P(z)L),\qquad
 (L,a,b,c)=(z-7,10,-1,-3)\quad\text{or}\quad(x,12,-1,14).
\]
In each case \((a,b,c)\) is missed. With \(z=8-x-y\), eliminate \(y\) between \(aF_2-bF_1\) and \(aF_3-cF_1\). The resultant is computed by exact integer determinant and interpolation at 129 points, sufficient as the Sylvester matrix has at most 16 rows and entries of degree at most 8. In both cases the resultant has degree 64. After removing the powers of \(x-i\) at integers \(0\le i\le8\), the degree-20 remainder has no zero on \([-1,10]\) by Sturm. For \(x=0,\ldots,6\), the first component vanishes. For \(x=7,8\) the two specialized polynomials have no common root in \([-1,9-x]\) except \(y=0\), by an exact gcd and Sturm test. Thus no admissible triple works. The argument includes witnesses on the boundary. It shows in particular why the cyclic construction cannot start at degree eight.

## Scope

All computation was local, using a single nice +15 Python process at a time, standard library only, no installations, external data, or edits outside this review directory. The explicit cutoff proof and the small sign-specializations are mathematical steps, independently of the finite scripts. No verification of global higher-dimensional classifications or general perturbation claims was attempted. The scripts named verify_* and their logs are the reproducible finite checks. Other local files, if retained, are exploratory only.
