# Independent review of the cubic transitions at 33 and 49

**Verdict.** I find no counterexample or gap affecting §§1–4 of [RESULT](../ref-cubic-den/RESULT.md). For exactly \(N=\binom{n+3}3-n-1\) distinct interior nodes on the closed standard real \(n\)-simplex, with a single integral common denominator and arbitrary real replacement equations of total degree at most three, the minimum denominator among admissible sets requiring \(n+1\) equations is \(n+4\) for \(33\le n\le48\) and \(n+5\) for every \(n\ge49\).

The proof for 33–48 still uses the original weight data. I checked them with a separate program and different bounds. For 49 and up **17 cubic root brackets suffice**, with no interval partition, file of weights or root finder. A smaller integer direction works as well.

## 1. Short replacement for the positive-branch part of §4

Take the stated \((B,E,p)=10^{-9}(16449207,5325045,765405)\), writing \(p\) for \(p_0\) in §4. Retain the argument there for \(0\le x\le2\) and \(-1\le x<0\). Put \(T=6/B\). The three roots of \(g(y)=v\) sum to 3, hence
\[
 W(v)=Z(v)-Z(-v)\quad(|v|\le H).
\]
In particular the two desired inequalities at \(x>2\) are \(R(t)>0\) and \(S(t)<0\) for \(0<t\le T\), where
\[
\begin{aligned}
 R(t)&=1+Z(Bt)+19Z(Et)+29Z(-pt)-Z(t),\\
 S(t)&=Z(Bt)+19Z(Et)+27Z(-pt)+Z(pt)-Z(t).
\end{aligned}
\]
Here \(S\) is the **negative** of the second left-hand side in §4. The extremal defect on the negative face is
\[
 N_-=Z(-6B)-Z(6B)-3Z(6E)-13Z(-6E)-29Z(6p).
\]

**Shape lemma.** For \(t>0\), let \(F(t)=C+\sum_j m_j Z(\lambda_j t)-Z(t)\) with \(m_j>0,\ \lambda_j<1\), all arguments above \(-H\) and some \(\lambda_j\ne0\). The derivative \(F'\) first increases and then decreases, allowing either segment to be empty. Indeed let \(y=1+Z(v),\ X=y^2\), and
\[
 q(v)=-Z''(v)=\frac{6y}{(3y^2-1)^3}>0,\qquad
 -v\frac{q'(v)}{q(v)}
 =\frac{(X-1)(15X+1)}{(3X-1)^2}.
\]
The derivative of the last expression with respect to \(X\) is \((12X+20)/(3X-1)^3>0\). Write \(e(v)=-vq'(v)/q(v)\). Since \(y>1/\sqrt3\), \(e\) increases with \(v\). Now \(t\,d\log(q(\lambda t)/q(t))/dt=e(t)-e(\lambda t)>0\). Thus \(q(\lambda t)/q(t)\) strictly increases for \(t>0\), even for negative \(\lambda\). Consequently
\[
 F''(t)/q(t)=1-\sum_j m_j\lambda_j^2 q(\lambda_j t)/q(t)
\]
strictly decreases. This proves the lemma.

Take \(a=26.638,\ c=238.69\). The following eight numbers have the indicated lower bounds, with integer numerators divided by \(10^{10}\).

| Quantity | Original direction | Smaller direction below |
|---|---:|---:|
| \(N_-\) | 31000 | 13000 |
| \(R(T)\) | 316000 | 270000 |
| \(R'(a)\) | 1672 | 7926 |
| \(R''(a)\) | 5402681 | 5402530 |
| \(R(a)-aR'(a)\) | 48554 | 145967 |
| \(S'(c)\) | 742 | 135 |
| \(-S''(c)\) | 545569 | 545615 |
| \(-S(c)-(T-c)S'(c)\) | 250744 | 204205 |

It follows that \(R\) is convex up to \(a\), and its tangent there is strictly positive on \([0,a]\). Beyond \(a\), \(R'\) starts positive and can cross zero only from positive to negative, so the minimum is at an endpoint. Conversely \(S\) is concave from \(c\) on and its tangent there is strictly negative on \([c,T]\). Before \(c\), \(S'\) starts at \(S'(0)=(B+19E-26p-1)/2<0\) and can cross zero only from negative to positive because \(S'(c)>0\) and the shape lemma holds. Since \(S(0)=0>S(c)\), this gives strict negativity on \((0,c]\). This includes the upper endpoint \(T\) and handles arbitrarily small positive \(t\).

**Manual arithmetic certificate.** For each row, each integer \(k\) encloses \(Z(\lambda t)\) in \([k,k+1]/10^7\) in the order shown. Substitute the endpoints into \(P\) and check the increasing branch. With \(y=1+Z\), the two derivatives \(1/(3y^2-1)\) and \(-6y/(3y^2-1)^3\) are respectively decreasing and increasing in \(y\) on that branch. Bound each signed summand at the two ends, multiplying by \(\lambda\) or \(\lambda^2\) for derivatives. At \(T\), \(Z(BT)=1\) exactly.

| \(t\) | \(\lambda\) in order | \(k\) for the original direction |
|---|---|---|
| 6 | \(-B,B,E,-E,p\) | −535764, 461094, 156078, −163752, 22883 |
| \(T\) | \(1,E,-p\) | 61916497, 5116089, −1906513 |
| \(a\) | \(1,B,E,-p\) | 20980943, 1721068, 645414, −103548 |
| \(c\) | \(1,B,E,-p,p\) | 52568724, 7877817, 3848513, −1083080, 811915 |

[short.py](short.py) checks exactly these 17 brackets and all eight inequalities by rational substitution. It also checks the alternative direction
\[
 (212950,-3503,(-1134)^{[19]},163^{[29]},0^{[n-49]}),
\]
using \((B,E,p)=(3503,1134,163)/212950\), the same \(a\) and \(c=238.68\). The last column above uses this adjusted \(c\). For either witness, write its normalized vector as \((1,-c_1,\ldots,-c_n)\). The explicit replacement equations for the candidate at denominator \(n+4\) are \(g(y_i)+c_i g(x)=0\) for \(1\le i\le n\). A common zero with \(g(x)\ne0\) would realize the missed direction. No minimality of the integers is claimed. short.log records both results. A separate chord and tangent check needs just 47 closed subintervals for the original independent.log and 45 for the alternative smaller-replay.log, on \([1,T]\). The exploratory search [smaller.py](smaller.py) was used only to suggest ratios. It discards candidates and includes failed trials. The proof uses none of its selection logic.

## 2. Independent verification for 33–48

[independent.py](independent.py) reads only the original [weights.z](../ref-cubic-den/weights.z). It imports no source verifier. The split tree is decoded recursively in right-child-first order, tallying the area over every time slab, including the strictly infeasible rectangles with \(r_0>z_1\). Each weight triple is nonnegative. Bound the sums for the three top free entries and the remaining \(n-4\) entries by their respective maxima. The latter must use both 29 and 44 because its sign is unrestricted. The fourth term in the linear combination has weight 1, so strict positivity is mandatory. The domains \(u_1=1,\ u_{2,3,4}\in[z_0,1],\ u_{5,\ldots,n}\in[r_0,z_1]\) follow by ordering. All four source terms at the prescribed times are defined, including \(dTp\) with \(|dTp|<H\).

The independent check uses precision \(10^{15}\) and verifies every proposed root by two polynomial substitutions on the relevant increasing branch. The input weights retain denominator \(2^{40}\). The source grid is retained so the stored splits have their intended meaning. The following bounds avoid all source curvature-error estimates.

* For \(j\in\{9/125,13/20\}\), \(f_j(u)=Z(jP(u))\) is convex throughout the enlarged grid. Set \(s=1+u,\ y=1+f_j(u),\ X=s^2,\ Y=y^2\). Implicit differentiation gives the sign of \(f_j''\) as the sign of \(s(3Y-1)^2-jy(3X-1)^2\). Away from \(s=1\), substitute \(j=y(Y-1)/(s(X-1))\) to get
  \[
   \frac{(X-Y)(3XY+X+Y-1)}{s(X-1)}.
  \]
  Here \(s\ge591/1024,\ y>5/6\) since \(P(-1/6)<-13H/20\), hence \(X+Y>1\). When \(s<1\) the scaled argument lies strictly above \(P(u)\), so \(y>s\) even just below the critical point. When \(s>1\), \(y<s\). Continuity covers \(s=1\).
* Use the chord for \(+f_a\) and a midpoint tangent for \(-f_d\) on each grid cell. Bound \(f_d'(u)=dP'(u)/P'(f_d(u))\) using the bracket end giving the lower tangent value after multiplication by the signed displacement. For the time term use a tangent of \(Z(dT)\) and chords for the negative multiples of \(Z\). The tangent at argument \(y^3-y\) is \((2y^3+v)/(3y^2-1)-1\) at argument \(v\). Any chosen \(y>1/\sqrt3\) works.
* For \(L(bP(u))/b\), take a chord at fixed admissible \(b\) by convexity of the increasing outer function and convexity of \(P\). Enlarge \(b\) at the knots by convex scaling as in the source. When \(\ell=93\) use \(64151/10^6>H/6\) at every knot except 1, where \(L(H)/H<11/10\) suffices.
* For \(u\ge0\), convexity of \(W\) and \(W(0)=0\) give \(-W(bP(u))/b\le-W(\beta P(u))/\beta\) at \(\beta=6/h\). Let \(m\) be the knot-cell midpoint, \(P_t(u)=P(m)+P'(m)(u-m)\), and take any \(0\le w<1/\sqrt3\) close to \(W(\beta P(m))\). Tangents to \(W\) at \(w-w^3\) and to \(P\) at \(m\) give the affine upper bound
  \[
  \frac{2w^3/\beta-P_t(u)}{1-3w^2}.
  \]
  For the fixed coordinate 1 simply use the bracket of \(W(6\beta)\).
* At a shared knot retain the larger upper value of adjacent affine bounds. Their nonnegative weighted sum then has an affine majorant on each cell with the indicated endpoint values. The maximum endpoint sum bounds the whole cell. The upper endpoint for \(D(r)\) is always at least \(-432/J\), and monotonicity on the true domain applies up to \(159/J\).

**Result.** The 77 slabs, 4,360 weighted rectangles and 12 discarded rectangles give the global upper bound
\[
 -992515585827750408638503/(2^{40}\cdot 10^{15}) < -0.00090.
\]
The least favorable cell has \(370\le T\le388\), \(-211\le1024r\le-207\), \(536\le1024z\le544\). This margin applies to the weighted sum in (3). See independent.log.

## 3. Source audit and suggested edits

* **RESULT 15–17.** At \(Q\le n+3\) at most \(\binom{n+2}n<N\) interior nodes fit. The cardinal functions form a basis by their values and the dimension. A mixed omitted function supported on omitted pure vertices cannot vanish when all corresponding pure components are nonzero. If \(r\) pure vertices remain, \(r\) mixed omissions must cover all \(\binom r2\) pure pairs to avoid a whole extra segment. For \(r=1,2,3\) the boundary zeros in [LOWER-EVEN](../ref-denom/LOWER-EVEN.md) work with \(D=3\) since \(2(n-2)\ge4\). Omitting all pure vertices leaves precisely the stated common zeros. A missed one-dimensional linear subspace permits quotienting the evaluation map. Conversely every replacement with at most \(n\) equations has a nonzero matrix kernel. This uses admissibility and the **closed** domain.
* **Upper bound.** I checked the three-index exchange in [ONE-UNIT-3](../ref-denom/ONE-UNIT-3.md) against [CYCLIC](../ref-denom/CYCLIC.md). The exchanged evaluation block is \(2I_3\), and on the grid the only new zeros at total four are those three nodes. For totals at least five the crude bound \(E\le S<2\binom{S-1}3\) suffices. For a pivot outside the cycle any consecutive pair works. The symmetric first-hit estimate uses \(5/4+1/42+1/12+1/24<3/2\), and the join estimate \(4+9/(4\sqrt3)-1/7-5/(6\sqrt3)>9/2\) is strict. The final barycentric coordinate is \((5-S)/(n+5)\).
* **RESULT 19–46 and [CUBIC-LOW](../equations/CUBIC-LOW.md) 5–23.** Rename the early switch parameter to \(T_0=H/\max|c_i|\) to distinguish it from \(T=6/b\). The sign test at \(K=1\) comes from \(1<x<2\), the one at \(K=3\) from \(0<x<1\). At a switch the defect has a strict sign even in a tie because the parameter is nonzero. In the first exceptional case the pair sums force the other entries to vanish, giving \(a_k=1/2\). The branch \(L(t/2)\) indeed extends to \(-6\). In the second case \(a_k=-1\) and reflection solves the problem. Intermediate paths only need the coordinate lower bounds. The sum constraint holds at a zero of the defect.
* At \(-6\) one upper root changes the lower sum by \(2-2v_j\). Thus \(1-\sum c_i>5/21>H/2\), giving the strict one-middle derivative for every \(j\). A lower-middle collision at \(Tp=-H\) is excluded even at the boundary. If \(c_4\le0\) then the three possible gains total less than \(9Hb/2<6b\), proving \(c_4>0\). In (1) the upper test has the plus signs shown, since \(M(-tp)-L(-tp)=1+W(tp)+Z(tp)\).
* **RESULT 50–58.** Jensen at 24 uses \(Z(24)=2\). At the late switch the gap is exactly \(\sqrt3\). One can shorten the quotient step by replacing \(g(X)\) by its tangent at \(X_0\), since \(kg(X_0)<nH g'(X_0)\). The rough lower bounds \(X_0-1>0.267+0.1547n\) already give \(g(X_0)>149.66\) and \(>163.29\) at 33 and 34. At 33, \(2.09<(34/33)(67/33)\). At 34, \(34\cdot0.385/163<1/12\). The claimed decrease then covers all higher dimensions.
* **RESULT 62–98.** The original chord proof also works. Its time coefficient satisfies \(6(9/26)^3<1/4\) before the extra factor \(d^{1/3}<1\), and \(\ell^{1/3}<16\) gives the stated error. For \(-f_d\), \(P'(f_d)>13/12\) is sufficient. The curvature cost for the cubic lower approximation of \(W\) is at most \(12+(36/93^2)(6\cdot6\cdot121+3\cdot36\cdot12)<36\). State explicitly that \(b<H/6\) is retained even on the first time slab, on which the nominal endpoint \(6/93\) is too large. The source verifier already handles this. replay.log reproduces the source margin of \(24163457499213205/2^{80}\) and all 112,266 row checks.
* **RESULT 109–124.** Say “for \(t\ne0\)” in the strict displacement estimate on line 109. On \([0,2]\), \(|g'|\le2\) proves the stated comparison at all three roots. At negative external \(t\), \(g(3v/5)\ge v\) for \(0\le v\le1/10\), and \(g(1/40)>1/25\) gives the derivative estimate. The four cheapest increments are simultaneously attainable because they are all first increments at distinct positions. At positive external \(t\) the largest passive right-hand side is \(pt<H\). Even at a negative critical value where the two non-lower branches coalesce, choosing either still pays at least the first increment. Extra zero coefficients cannot lower these minima. The original 6,974-interval code reproduces both reported margins. The shape lemma above eliminates the split at 1 as well as that whole subdivision.

## 4. Reproduction and limits

Run from this directory, one process at a time.

    nice -n 15 python3 -IBS independent.py
    nice -n 15 python3 -IBS short.py

The replay log contains OS, architecture, interpreter, input hashes and original verifier commands. The proof programs use only Python standard library integer and rational operations. No code change to the original files, external lookup, publication or installation was made. This review concerns the stated dimensions and point count. It does not certify the other dimensions, a different domain, perturbation stability or the minimality of the cardinality.
