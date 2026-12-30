# Two lattice exchanges and the obstruction at the counting endpoint

Scope. Let the domain be the closed standard simplex. Require exactly
\(N=\binom{n+D}n-n-1\) distinct interior points with one common positive integer denominator in barycentric coordinates. Equations are arbitrary real polynomials of total degree at most \(D\). This note treats \(n\ge3,\ n+D\ge6\), excluding \((4,2)\).

**Conclusion.** The audited upper bound \(Q_{\min}\le n+D+2\) holds throughout this scope. It is exact for every even degree here and for \((3,3)\). In every degree the only possible configuration at \(Q=n+D+1\) omits exactly the pure lattice vertices. Whether that configuration works in other odd cases is a separate question.

* For \(D\ge4\), two exchanges suffice in every dimension in scope. One uniform argument covers all but \((3,4)\), where a sign-dependent choice of pivot works. For a shorter text in this last case, the existing four-exchange example is sound.
* For \(D=3\), two disjoint exchanges suffice in \(n\ge4\), with the original three-cycle in \(n=3\). One can instead keep the three-cycle in every dimension and use the same simplified estimates below.
* For \(D=2\) keep the five-cycle proof of Section 7. The common lower-bound proof below includes it without a separate quadratic calculation.

## A uniform upper-bound lemma

**Lemma.** If \(D\ge4,\ n\ge3,\ (n,D)\ne(3,4)\), two exchanges of lattice points suffice for \(Q=n+D+2\). The proof is independent of parity. In particular it works for \(D=5\) starting in dimension three.

Put \(k=D-2\), \(g(z)=\prod_{r=0}^{k+1}(z-r)\), \(S=\sum x_i\),
\(f(S)=\binom{S-1}D\), and write \(P_\alpha(x)=\prod_i\binom{x_i}{\alpha_i}\).
Use the following two indices, padding by zeros.
\[
  \alpha=(k,1,1),\qquad \alpha'=(1,k,1)\quad(k\ge3),
  \qquad
  \alpha=(2,1,1,0),\qquad \alpha'=(1,2,0,1)\quad(k=2).
\]
Call the displayed three or four coordinates the core. On the grid
\(\{0,\ldots,D-1\}^n\) take the nodes of totals 1 through \(D\), deleting
\(\alpha,\alpha'\) and inserting \(\alpha+e_1,\alpha'+e_2\). Take
\[
  g(x_i)\ (1\le i\le n),\qquad
  h=f(S)-\frac{P_\alpha+P_{\alpha'}}{k+1}.
\]

**Interpolation.** The original evaluations are independent by triangularity of the binomial products, and there are \(N\) nodes. The two products are cardinal on the original nodes. The coordinatewise maximum of the two indices has total at least \(D+2\). Hence at total \(D+1\) at most one product contributes, with value \(k+1\) only at the two inserted nodes, and at most 2 elsewhere. The exchange block is \((k+1)I_2\), so independence persists. At total \(S\ge D+2\), Vandermonde bounds the sum by \(\binom SD\le(k+1)f(S)\), strictly except possibly at \((D,S)=(4,6)\). There the first inequality is strict since some submultiset of size four has type \(3+1,2+2\) or \(1+1+1+1\). Thus the joint zeros are exactly the stated nodes, and these equations form a kernel basis by dimension and \(h(0)\ne0\). The chart \(q_i=(x_i+1)/Q\), with the last barycentric coordinate by subtraction, contains \(x_i>-1,\ S<D+2\) in its interior.

**Choice of pivot.** Put \(B_r=\max_{[r,r+1]}|g|\) for \(r=0,1\). Use \(r_i=1\) on the core and \(r_i=0\) elsewhere. Given a line \((a,b)\) with \(a\ne0\), choose \(j\) maximizing \(|a_i|/B_{r_i}\), and let \(T=B_{r_j}/|a_j|\). Choose one of the two deleted nodes whose \(j\)th entry equals \(r_j\). By symmetry denote it by \(\alpha\). Its value of \(h\) is negative, while at \(\alpha+e_j\) it is positive.

On \([-T,T]\) take the inverse branches \(g(x_i(t))=ta_i\) from \(\alpha\). They exist by Rolle, reflection about \((k+1)/2\) and \(B_0\ge B_1\), the last comparison following from \(|g(z+1)/g(z)|=(z+1)/(k+1-z)\) on \((0,1)\). Outer branches stay above \(-1\) since \(|g(-1)|>B_0\). Equalities at critical values require only continuity. On the half-interval sending coordinate \(j\) into its designated gap, the second branch from the right endpoint joins it at \(|t|=T\).

Write \(\lambda=|t|/T\) and let \(w\) be the displacement on the increasing part of \(|g(1+w)|=\lambda B_1\), so \(0\le w\le w_*\le1/2\). Indeed the shape on \([1,2]\) for \(k=2\) is symmetric and every further factor is positive decreasing there. Here \(w_*\) is the displacement at the maximum. The three nonzero starting coordinates move by at most \(w\), by reflection and the following ratio, extended continuously at zero.
\[
 R(w)=\frac{|g(1-w)|}{|g(1+w)|}=\prod_{r=2}^{k}\frac{r+w}{r-w}\ge1 .
\]
When \(k=2\), the fourth core coordinate from zero also moves by at most \(w\), since \(|g(-w)|\ge|g(w)|\ge|g(1+w)|\).

The second branch at the pivot adds at most \(1-w\). This is immediate for gap \([1,2]\). For gap \([0,1]\), use that \(R\) is increasing and \(R(w_*)\le B_0/B_1\). Then \(|g(1-w)|\le\lambda B_0\), so the right-hand branch lies at or to the left of \(1-w\), as the maximum of \(|g|\) in \([0,1]\) is at or to the left of \(1/2\). This last observation follows from the factor \(z(1-z)\) times positive decreasing factors.

**One estimate for all degrees.** If \(S(t)<D+1+w\) throughout the symmetric interval, both joined branches stay inside the chart. The opposite endpoint signs of \(h-tb\) give the required nonzero value by continuity. Otherwise take a first hit \(S(t_0)=D+1+w\) in order of increasing \(|t|\). Both intervals up to \(\pm t_0\) stay inside the chart. Label the hit with \(+\) and its opposite time with \(-\). The shifts of each nonzero starting coordinate have opposite weak signs, and each coordinate starting at zero satisfies \(y_++y_-\ge0\), since \(|g(-z)|\ge|g(z)|\) on \([0,1]\). Hence
\[
 S_-\ge D-1-4w\ge D-3,\qquad f(S_-)\ge-1/(4D).
\]
For the latter bound, use \(f(D+\delta)=\prod_{r=0}^{D-1}(\delta+r)/D!\). On \([-3,0]\) the first four normalized factors are bounded below by \(-1/16\), by reflection about \(-3/2\) and \(|\delta|(1+\delta)\le1/4\) on \([-1,0]\). The remaining nonnegative product is at most \(4/D\).

Set \(A=\binom{k+w}k\). At the two times together
\[
 P_{\alpha,+}+P_{\alpha,-}\le1+A(1+w)^2.
\]
Each positive factor exceeds its initial value at most once, so putting all increases on one side bounds the sum. The second product contains a factor \(\binom{1+s}k\) with \(|s|\le w\). It has modulus at most \(w A/[k(k-1)]\), since after extracting \((-1)^{k-2}s(1+s)/[k(k-1)]\) the other factors are \(1-s/r,\ 1\le r\le k-2\). For \(s\ge0\) use \(1+s\le A\), and for \(s\le0\) use \(1+s\le1\). Thus
\[
 |P_{\alpha',+}|+|P_{\alpha',-}|
 \le \frac{2w A(k+w)}{k(k-1)}
 \begin{cases}w&k=2,\\ 1+w&k\ge3\end{cases}
 \le\frac74 w A.
\]
Since \((k+1) f(S_+)=(k+1)A(1+w/(k+1))(1+w/(k+2))\ge A(3+7w/4)\), we obtain
\[
 (k+1)(h_++h_-) > A(2-2w-w^2)-\frac54>0 .
\]
Indeed \(A\ge1+3w/2\), and \((1+3w/2)(2-5w/2)\ge21/16\) on \([0,1/2]\). The linear terms \(tb\) cancel. Since \(h(\alpha)<0\), one of the two intervals gives a zero of \(h-tb\) at nonzero parameter. The vertical line is met at the origin. The kernel criterion in Section 2 finishes the proof. Nothing here requires or asserts persistence under perturbation.

## A shorter lower-bound argument

Counting interior lattice points strictly excludes \(Q\le n+D\), since \(\binom{n+D-1}{n-1}>n+1\) in the stated range. At \(Q=n+D+1\) put \(m=n+1\), \(x_i=Qq_i-1\), so \(\sum x_i=D\) and \(x_i\ge-1\). The products \(P_\alpha\) with \(|\alpha|=D\) on these \(m\) coordinates form a cardinal basis on all nonnegative integral candidates. The \(m\) omitted products form a basis of the kernel. A missed line allows projection to \(n\) equations. An extra common zero on the closed simplex precludes admissibility.

Write \(r\) for the number of retained pure vertices \(De_i\). Exactly \(r\) mixed products are omitted. Each must involve a retained pure index, since nonzero values of all omitted pure products force every product on those indices to be nonzero. Moreover, each pair of retained pure vertices needs a mixed omitted product supported on that pair, else the entire segment vanishes. Thus \(\binom r2\le r\), so \(r\le3\).

* For \(r=1\), put the retained coordinate at \(-1\) and another coordinate in the mixed product at zero. For \(r=2\), besides the required pair product there is a second mixed product. Set one retained coordinate occurring in it to zero and the other to \(-1\). In either case distribute \(D+1\) integrally among the other \(n-1\) coordinates, each at most \(D-1\). This is possible even for quadrics in the stated range and gives a forbidden boundary zero.
* For \(r=3\) the mixed products are supported on precisely the three pairs. For \(D=2\), two nonzero pair products force the third nonzero. For \(D\ge4\), choose a triangle vertex \(i\) so the sum of the exponents at the opposite ends of its two incident edges is at least \(D\), their average over the three choices. Put \(x_i=-1\) and put one omitted pure coordinate at \(D-1\). Distribute two units on the remaining two vertices, each strictly below its indicated exponent. Set all unused coordinates to zero. The two-unit total is less than \(D\), so the third edge product vanishes as well. This also handles cubic triangles with a sink, directing edges from exponent 2 to exponent 1. In the only remaining case \(D=3\) with a directed cycle \(1\to2\to3\to1\), require the first edge and all omitted pure products zero, and second and third edge products nonzero in ratio \(3:1\). Then \(x_1=1\) and \(k=x_2+x_3\le2\) is integral. With \(z=x_2\), the ratio \(z(z-1)/(k-1-z)\) equals \(-z,1-z,z(1-z)/(1+z)\) for \(k=2,1,0\), respectively. Each is at most 2 on its feasible domain. For \(k\le-1\), both \(x_2,x_3\) are nonpositive and the ratio is nonpositive.

Thus **only omission of all pure vertices can ever attain the counting endpoint** in the stated range. This conclusion needs no parity restriction. The all-pure omission is admissible, since its equations force every coordinate to belong to \(\{0,\ldots,D-1\}\). For even \(D\), put \(g(u)=\prod_{j=0}^{D-1}(u-j)\) and ask for two pure values in ratio \(1:-1\) with the rest zero. Let the two coordinates be \(x,y\). Then \(s=x+y\le D\) is integral. They are nonintegral since nonzero integral falling factorials of even degree have positive sign. For \(d=D-1-s\), reflection yields \(g(y)=g(x+d)\). If \(d\ge0\), cancellation gives
\[
 \frac{g(y)}{g(x)}
   =(-1)^d\prod_{\ell=1}^d\frac{x+\ell}{y+\ell}.
\]
All factors are positive and, for \(x\ne y\), strictly on the same side of one. If \(d=-1\), the ratio is \(-y/x\), which also cannot be \(-1\) for opposite nonzero values. This proves the matching lower bound also for quadrics.

## Two exchanges also work for the three-dimensional quartic

The existing four-exchange example in ONE-UNIT-34.md is shorter if one allows that single exceptional table. Here is a two-exchange version, avoiding any finite table. Write the coordinates as \((x,y,z)\), put \(g(u)=u(u-1)(u-2)(u-3)\), and set
\[
 h=\binom{S-1}4-\tfrac13\binom x2 yz-\tfrac12 y\binom z3.
\]
Delete \((2,1,1),(0,1,3)\) and insert \((3,1,1),(0,2,3)\). The maximum of the two deleted indices has total 6, so the exchange block is diagonal with entries 3, 2. Both terms subtracted in \(h\) are nonnegative on the grid and sum to at most \(9+3/2<15\) for \(S\ge7\). For \(S=6\), the first term subtracted is at most 2 if \(x=3\), at most \(4/3\) if \(x=2\), and zero otherwise. The sum is below 5. This proves the grid and kernel assertions.

The central gap \([1,2]\) has capacity \(B=9/16\), the outer gaps capacity 1, since \(g(u)=(u^2-3u+1)^2-1\). Either \(y\) or \(z\) can move up the central gap from the first deleted node, or \(x\) can move up \([0,1]\) from the second. The three final values of \(h\) are \(1/3,1/3,1/2\), respectively. Given \((a_x,a_y,a_z)\ne0\), use the following rule.

1. If either \(y\) or \(z\) has maximum absolute coefficient, move that axis. Both fixed roots have the needed capacities.
2. Otherwise \(|a_x|\) is largest. Move \(x\) unless \(a_y\) has opposite sign to \(a_x\) and \(|a_y|>B|a_x|\). Indeed \(ta_x\) is negative, the fixed root 3 admits both signs to height 1, and the fixed root 1 admits negative values to height 1 and positive to height \(B\).
3. In the exception take the larger absolute coefficient among \(y,z\) of sign opposite to \(a_x\). On this central motion \(ta_x<0\), so the root 2 moves towards 3 with capacity 1. Its required height is less than 1. The other fixed root 1 needs positive height at most \(B\) or negative height less than 1, by the pivot choice.

When the moving central coordinate is \(1+w\), the other coordinate from 1 is at most \(1+\min(w,1-w)\) by symmetry and monotonicity on the central gap. Also \(x<3\), so \(S<6\). On the outer motion \(x\le1,\ y\le3/2,\ z<7/2\) since \(g(7/2)>1\), so again \(S<6\). The joined-branch argument applies.

## Cubics with simpler estimates

For \(n\ge4\) one can again use just two exchanges. Delete \(2e_i+e_j\) for the two disjoint ordered pairs \((i,j)=(1,2),(3,4)\), and insert \(2e_i+2e_j\). For \(n=3\) use the three directed edges of a three-cycle. The same three-cycle also works in larger dimensions. In all cases use \(g(u)=u(u-1)(u-2)\) and put
\[
 E=\sum_{(i,j)}\binom{x_i}2 x_j,\qquad h=\binom{S-1}3-E/2.
\]
Different deleted indices have coordinatewise maximum of total at least 5. The exchange block is \(2I\), and \(E\le S<2\binom{S-1}3\) on grid points of total at least 5, since the second indices are distinct. Choose a pivot \(k\) maximizing \(|a_k|\), and a pair \((i,j)\) avoiding it. From its deleted node \(P\) and that node plus \(e_k\), denoted by \(T\), the two paths meet when \(t=t_*=2/(3\sqrt3 a_k)\). Their initial values of \(h\) are \(-1/2,+1/2\).

For \(|t|\le |t_*|\) write the three branches at each coordinate as
\[
 L=v+w,\quad M=1-2w,\quad U=2-v+w,\qquad
 2w(1-4w^2)=ta_\ell,\quad v=1-\sqrt{1-3w^2},\quad |w|\le p=1/(2\sqrt3).
\]
Here \(w\) is odd, \(v\) even. The ranges are \(-1/6<L<1/2,\ 0<M<8/5,\ 1<U<13/6\), by evaluation at the critical levels.

If \(S(P)\) first hits \(9/2\) in order of increasing \(|t|\), the opposite-time total exceeds 1 since the two totals sum to at least \(6-2v_i\). The two binomial terms sum to at least \(35/16-1/10\), since the minimum of \(\binom{S-1}3\) for \(S\ge1\) is \(-1/(9\sqrt3)\). The average of the two \(E\)'s is at most
\[
 \frac{1+\binom{13/6}2(8/5)}2
       +\frac{12}{25}\frac12+\frac18\frac{13}{6}
 <\frac{35}{16}-\frac1{10}.
\]
Indeed only one of the opposite shifts at each of \(U_i,M_j\) can be positive. For the other two cycle terms use \(|\binom M2|\le12/25\), \(|\binom L2|\le1/8\). In the disjoint case just one other term occurs, bounded by \(1/16\). The sum of the two values of \(h-tb\) is positive, as needed.

Otherwise \(S(P)<9/2\). For \(t=s t_*,\ 0\le s\le1\), use stars for values at \(t_*\). Since \(w(t)=s w^*(1-4(w^*)^2)/(1-4w(t)^2)\), one has
\[
 |w(t)-s w^*|\le s p/3,\qquad w_k(t)\ge 2sp/3.
\]
The remaining lower branches outside \(i,j,k\) have convex sum \(Z(t)\) with \(Z(0)=0\), by inversion of the increasing concave cubic on its left branch. Thus
\[
 S(T)=4+Z(t)-v_i+w_i-2w_j-2w_k
 < 4+s\left(\tfrac12+1-\tfrac{\sqrt3}2+\tfrac{5p}3\right)\quad(s>0),
\]
using \(S(T(t_*))=S(P(t_*))<9/2\). For \(s\le\sqrt3/2\) this is below 5, since \(3\sqrt3/4-1/3<1\). For larger \(s\), the increment \(M_k-L_k\le1-s/\sqrt3\) is at most \(1/2\). Both paths are inside the chart and the initial signs finish the argument.

## Audit of the original proofs and limits of the checks

* EXACT-2.md and Section 7. The five-cycle gives exactly five new triples, and the odd cycle determines the remaining coefficients uniquely. In the path calculation the edge difference is \(d-(r_i r_{i'}+r_j r_{j'})/2\). The first-hit comparison and \(2+5\sqrt2/4<4\) are valid, including ties. LOWER-2.md is sound, though the extra boundary zero already excludes the cases \(r=1,2\).
* LOWER-EVEN.md and EXACT-33.md. The telescoping quotient is valid also at negative integral sums of the two remaining coordinates. In the cubic pure case the inverse derivatives at \(0,1,2\) are \((1/2,-1,1/2)\) and \((3/4,0,-3/4)\). When \(c+d=1\), the limiting bracket 2 forces the outer roots. Integrating the inverse derivative between \((1-\epsilon)t\) and \(t\) makes the remainder uniform after division by \(\epsilon t\). The nonzero second derivative contradicts the opposite estimate. Otherwise the bracket forces roots and the first-order constraint leaves only \(a=b=0,\ \{c,d\}=\{1,2\}\). Here the linear coefficient vanishes identically and the coefficient of \(t^2\) tends to \(3/4\). I find no gap in the sequence argument excluding \(Q=7\). It gives no explicit numerical cutoff for \(\epsilon\).
* CYCLIC.md §§1–2, ONE-UNIT-3.md, ONE-UNIT-34.md, ONE-UNIT-45.md and ONE-UNIT-6.md. I find no counterexample to the constructions or arithmetic error affecting the bounds. Of the two moving branches in the older \(D\ge5\) construction only the branch **from 2** needs both signs. The branch from 3 is used only inside \([2,3]\). Do not require the other gap at 3 to have that capacity. The original degree-four, degree-five and degree-at-least-six error margins simplify to \(29/128,2861/304000,1069/38400\) respectively. The old three-dimensional quartic block and all its grid zeros also check directly. The nearby file referenced as ONE-UNIT.md in the old notes is under ../equations/. The coarser \(+35\) cutoff and perturbation conclusions are unnecessary for this result.
* For the new proof retain both ingredients together. The number of factors depending on passive coordinates stays bounded because there are only two exchanges. The inactive axes outside the core use the **outer** gap capacity, so their branches must be compared at equal fractions of their respective maxima. The increasing ratio \(R\) gives precisely that comparison. Equal maxima and simultaneous critical points are harmless for continuity, but the strict hypotheses of the stability lemma in Section 5 are not established.

The finite checks run locally on native macOS arm64 with Python 3.14.4, using only the standard library, one process at a time. From this folder run

    nice -n15 python3 -IBS verify.py

The log verify.log records 57 exact grid checks covering 388,110 grid points and 32,954 selected nodes. All exchange blocks have full rank modulo 65537, as do the full monomial matrices in 23 of the smaller cases. The script also tests the three-dimensional quartic pivot rule on 50,652 nonzero integer vectors in \([-18,18]^3\), the displayed rational margins and 7,537 representative extra boundary zeros after relabeling retained pure vertices. The representative test uses the simpler distribution \((-1,0,0)\) on the retained triangle whenever \(n\ge4,D\ge3\), which leaves enough room on the other coordinates. search.py and search.log record a small exploratory search, without any impossibility inference. These finite checks supplement the proofs. They cannot establish all-direction coverage, general degree or dimension, stability, or minimal cardinality.

Source paths and hashes at the review are recorded in inputs.sha256. No remote resources or external systems were used.
