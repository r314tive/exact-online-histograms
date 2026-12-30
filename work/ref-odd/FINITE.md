# Optional finite extension to all odd degrees at least 15

**Result.** With the elementary proof in REVIEW.md for odd \(D\ge199\), the exact finite checks in `verify15.py` give the same conclusion for **all odd \(D\ge15\), every \(n\ge2\)**. This is a sufficient cutoff. The check covers continua of coefficients by inequalities. It is not a sample search. No conclusion for \(D<15\) is inferred from this computation. All directions are real. Witnesses remain strictly inside the barycentric simplex.

Run `nice -n 15 python3 -IBS verify15.py` in this folder. The saved `verify15.log` records 92 degrees, 45,611 scalar cells in the plane, 184 extra one-path certificates and 30,810 contributing intervals for \(m\ge4\). The extra paths are used only through \(D=41\). All checks use integers or rational numbers, including gap enclosures. There is no dependency other than the Python standard library. The earlier exploratory sweeps in this folder are not proof inputs. In particular, failure of a sufficient coverage test in a preliminary sweep is not a missed direction.

## Analytic parts of the finite check

Keep the notation and ordering of REVIEW.md. Assume throughout \(15\le D\le197\), odd. Set \(m=n+1\), \(\rho=|a_2|=\max_{\ell>1}|a_\ell|\), \(a_1=1\). With \(m=3,4\), the short exterior argument in REVIEW.md works for
\[
             \rho<\frac1{4(m-1)DH}.
\]
Indeed \(T_0=p(D+1/(2H))<2D\) and \((m-1)\rho T_0<1/(2H)\). All inputs on the other branches are below \(1/(4H)\).

For \(m\ge5\), take \(\rho<\mu=6D^{-5}\), \(U=D(D+1)\), \(T=5U\). The program checks \(3H\mu T<0.095,\ \mu T<0.01\) and \(|p(0.7)|,|p(1.3)|>\mu T\) exactly for every degree. Thus the root-1 branch satisfies \(|X_1(v)-1|\le0.3\) for \(|v|\le\mu T\), by the unique extremum in either gap.

For \(|v|\le3\mu T\), the root-zero branch satisfies
\[
           0.8 H v^2\le X(v)-v\le1.3 H v^2 .                 \tag{f}
\]
For \(v\ge0\), \(v\le x=X(v)\le1.13v\), since \(p(1.13v)\ge1.13v(1-1.13Hv)\ge v\) and the branch increases up to \(1/(2H)\). Now \(x(1-e^{-Hx})\le x-v\le Hx^2\) gives (f). For \(v<0\), \(y=-X(v)\) satisfies \(y(1+Hy)\le |v|\le ye^{Hy}\), so
\[
       e^{-2H|v|}Hv^2\le Hy^2\le |v|-y\le Hy^2e^{Hy}\le e^{H|v|}Hv^2 .
\]
This proves (f) without a dimension-dependent remainder.

Line 69 of the draft again yields \(\sigma>-5/4\). To find a strictly positive \(1+\sigma-Da_k\), use the same test as in REVIEW.md at \(\xi=1/(2H)\). Both nonzero roots in either test use only \(|v|\le\mu\). On \(|z|\le2C_k\mu\le D^2\mu\) the product argument works since \(2H D^2\mu=12H/D^3<0.02\). The endpoint lower bound is positive since \(2D^2\mu<0.004\). If all derivatives vanish, the alternative pair \(D-2,2\) gives a negative derivative as in line 81.

Compare the exterior branch with all other coordinates at 0 up to \(3T\), and with the chosen \(k\) at 1 only up to \(T\). The signs force \(R(T)>-3.4\) and \(R(3T)<-1\). Indeed \(D+1<Z(T)<D+2\), since \(p(D+2)=U(D+2)/2\), and the root-1 correction differs from 1 by at most \(0.3+1.13\mu T<0.4\). With \(W=HVT^2\), (f) gives
\[
  3.3W\le R(3T)-3R(T)<9.2,\qquad
  \sigma T\ge R(T)-1.3W>-7.1 .
\]
For \(t=p(D+1/2)\), \(R(t)\ge\sigma t>-(7.1/5)\sqrt{2/(D+2)}>-1/2\), a contradiction. This proves the required uniform small-entry assertion, including zero components.

## Rational gap enclosures and the two-path test

The routine `bounds` locates the unique maximum of \(|p|\) in each left gap by 16 dyadic bisections. At \(k+z/L\), \(L=2^{16}\), the variables \(n,d\) are the integer product of the linear factors \((k-j)L+z\) and its derivative in \(z\). The sign of \(nd\) determines the side of the maximum. If it is zero, the chosen closed half still contains the maximum. The lower bound evaluates both ends of the final bracket. The upper bound multiplies the largest possible absolute value of each factor separately. Reflection gives the other half. All bounds share the positive factor \(L^D(D-1)!\), with the exterior threshold \(D\) stored as \(L^D D!\). Subsequent common rescaling rounds the bounds outwards.

The routine `row_intervals` forms inward intervals of (1). When \(i=0\) the first coordinate uses its negative exterior on the second path. The lower endpoint is conservatively taken as \(1.1 M_j/D\), so that the coordinate stays above \(-1\). For all other indices (1) is unchanged. For a fixed sign of \(a_2\), keep rows with \((-1)^{j-i}=-\operatorname{sgn} a_2\). The derivation of (c) in REVIEW.md holds for every tuple of residual roots in \([0,j-1]\) summing to \(s=D-i-j\).

## The check for \(m\ge4\)

Write \(r=2\) for \(m=4\), \(r=3\) for all \(m\ge5\). Allow any \(r\) of the residual slots, setting all other roots to zero. A single row with \(j\ge3\) and \(2\le s\le r(j-1)-2\) suffices to rule out a missed direction. Take any two residual slots among those \(r\). Assign their sum \(w\) between \(2\) and \(2(j-2)\), leaving \(s-w\) between 0 and \((r-2)(j-1)\), which is possible by those inequalities. Three successive allocations of \(w\) between these two slots in \([0,j-1]\) now force both coefficients to vanish, as in REVIEW.md. This works for every pair because the \(r\) slots were arbitrary, even in unbounded dimension. Hence (c) gives \(\rho=C_i/C_j\) with all other components zero.

If \(i=j\), use reflection as in the draft. If \(0<i<j\), take
\[
    x_1=i-1+\delta,\quad x_2=j-1-\delta,\quad x_3=s+2,
    \qquad 0<\delta<1,
\]
with other coordinates zero. The signed ratio \(p(x_2)/p(x_1)\) has the prescribed sign, and its magnitude has limiting values \(C_{i-1}/C_{j-1}<\rho<C_i/C_{j-2}\). For \(i=0\) take \(x_1=-\delta,\ x_2=j-2+\delta,\ x_3=D-j+2\). The limiting magnitudes are \(1/C_{j-2}>\rho\) and 0, with the same required sign. In either case the third coordinate is a root and the intermediate value theorem applies.

The program covers the required closed \(\rho\)-interval from 1 downwards for each sign, using the threshold \(1/(12DH)\) for \(r=2\) and \(6/D^5\) for \(r=3\). It may merge the windows for \((i,j)\) and \((i+1,j-1)\), since the former's exact upper endpoint \(M_{j-1}/M_i\) is the latter's exact lower endpoint. This removes spurious gaps from inward rounding. The merge only uses rows that separately qualify. Both windows include the common endpoint.

## The check for \(m=3\)

On each closed cell between successive interval endpoints, every active row forces
\[
           a_3=\beta(\rho)=(-1)^j(C_i-\rho C_j)/C_s .
\]
Intersect these equalities and \(|\beta|\le\rho\) by rational linear inequalities. An empty intersection precludes a missed direction. The point \((1,-1,0)\) is realized by reflection. For an unresolved affine segment, check one path on its two endpoints and subdivide as needed. If there are no rows, use the trapezoid \(l\le\rho\le h,\ A\rho\le a_3\le B\rho\), initially \(A=-1,B=1\). The subdivisions preserve the full closed segment or trapezoid. A failure at the depth limit throws an error. Empty interiors and ties are not dropped. Degenerate two-path intervals may be ignored because taking fewer necessary conditions only enlarges the set requiring proof.

Here is the one-path certificate used by `path`. Choose a starting triple of roots \(k_r\) summing to \(D\), coordinate \(i\) with nonzero fixed coefficient sign, and a finite adjacent gap in direction \(\delta=\pm1\). Put \(q=\operatorname{sgn}(B_{k_i}a_i)\), \(d=\sum_r B_{k_r}a_r\). Traversal gives \(t\) of sign \(\delta q\), a final defect \(\delta\), and an opposite initial defect if \(qd<0\). For every stationary coordinate \(r\), check that its incident capacity in the direction of \(\delta q B_{k_r}a_r\) suffices. Explicitly both linear inequalities
\[
   \pm\delta q(-1)^{k_r}a_r M_g \ \le\ |a_i| M_{f_\pm}
\]
must hold, where \(g\) is the moving gap and \(f_\pm\) are the upper and lower gaps at \(k_r\). A nonpositive left side needs no check. The lower exterior uses \(D/2\), the upper exterior may be restricted to \(D\). Equal or reflected gaps are compared exactly. All inequalities are linear after fixing the mover sign, so checking vertices covers their convex hull. The code permits \(qd=0\) only at the separately realized point \((1,-1,0)\). A convex combination involving any nonexceptional vertex retains strict inequality, and all other combinations are just that point. This verifies all residual cells by continuity with no unproved assertion about plotting, sampling or numerical tolerances.
