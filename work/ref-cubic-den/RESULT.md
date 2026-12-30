# Cubic common denominators in every sharp dimension

The domain is the **closed** standard real \(n\)-simplex. The set consists of exactly \(\binom{n+3}3-n-1\) distinct **interior** points. A single positive integer \(Q\) clears every barycentric coordinate of every point. Descriptions can use arbitrary real polynomials of total degree at most three. For sets requiring \(n+1\) equations the least possible \(Q\) is
\[
 \boxed{
 \begin{cases}
 n+4 & 4\le n\le10\ \text{or}\ 33\le n\le48,\\
 n+5 & n=3,\ 11\le n\le32\ \text{or}\ n\ge49 .
 \end{cases}}
\]
The two new transitions use finite integer certificates. No monotonicity in the dimension is assumed. The proof for \(n\ge49\) uses a direction of mixed signs and allows arbitrarily many additional zero coefficients.

## 1. Reduction and common sign tests

Counting gives \(Q\ge n+4\). The three-coordinate exchange in [ONE-UNIT-3.md](../ref-denom/ONE-UNIT-3.md) gives \(Q\le n+5\) for every \(n\ge3\). At \(Q=n+4\) put \(x_i=Qq_i-1\) in all \(n+1\) barycentric coordinates. Thus \(\sum x_i=3,\ x_i\ge-1\). On the nonnegative integral nodes of this hyperplane the degree-three cardinal functions are \(\prod_i\binom{x_i}{\alpha_i}\), \(|\alpha|=3\). Exactly \(n+1\) nodes must be omitted. For \(n\ge4\) the mixed omissions are impossible by [LOWER-EVEN.md](../ref-denom/LOWER-EVEN.md), lines 5–15, using only \(2(n-2)\ge4\) in its last case.

The only candidate left omits all pure vertices. Its kernel basis is \(g(x_i)\), with \(g(x)=x(x-1)(x-2)\). The common zeros are exactly the retained nodes. Thus \(n+1\) equations are necessary precisely when the nonzero evaluations meet every real line through the origin. A missed line allows projection with that kernel. See [the draft](../../equations/equations.tex), lines 206–223. For \(n=3\) use [EXACT-33.md](../ref-denom/EXACT-33.md), and for \(4\le n\le10\) use [CUBIC-LOW.md](../equations/CUBIC-LOW.md). For \(11\le n\le32\) see [CUBIC-RANGE.md](../equations/CUBIC-RANGE.md) or the separate proof in §5. The line-level review is in [AUDIT.md](AUDIT.md).

Normalize a possibly missed direction to \((1,-c_1,\ldots,-c_n)\) with \(|c_i|\le1\) and \(c_1\ge\cdots\ge c_n\). Write \(x\) for the first coordinate, \(g(x)=t\), and \(g(y_i)=-tc_i\). Put
\[
 H=2/(3\sqrt3),\quad P(u)=u(u+1)(u+2),\quad
 Z=P^{-1}\text{ on }[-1+1/\sqrt3,\infty).
\]
Here the interval specifies the increasing branch of \(P\), so the domain of \(Z\) is \([-H,\infty)\). Write \(W\) for the inverse of \(w-w^3\) on \([-1/\sqrt3,1/\sqrt3]\). At argument \(v\in[-H,H]\) the branches of \(g^{-1}\) through \(0,1,2\) are
\[
 L(v)=-Z(-v),\qquad M(v)=1-W(v),\qquad U(v)=2+Z(v).
\]
The lower branch continues for all \(v<0\), down to \(-1\) at \(v=-6\). The positive external first coordinate is \(2+Z(t)\) for \(t>0\). The negative one is \(-Z(-t)\) for \(-6\le t<0\).

For a missed line with \(n\ge4\), the sign and switch argument in CUBIC-LOW lines 5–23 gives \(\max_i|c_i|<H/6\). All \(c_i=0\) would give a pure vertex. Write \(K\) for the total of the passive starting indices \(0,1,2\). The defect is \(x+\sum y_i-3\). Follow the continuous branches until a switch or a lower face, including the endpoint. At negative external \(t\), \(K\le2\) forces negative defect and \(K\ge4\) positive. At positive external \(t\), \(K=0\) forces negative defect.

In fact every single middle branch (\(K=1\)) has **positive** defect for positive external \(t\) wherever it and the other lower branches continue. At \(t=-6\), \(K=2\) using one upper branch gives
\[
 3\sum c_i\le\sum L(6c_i)<2+2v_j<16/7,
 \qquad v_j=1-\sqrt{1-3W(6c_j)^2/4}.
\]
The first inequality uses the tangent of convex \(L\) at zero. Thus \(1-\sum c_i>5/21>H/2\), so the derivative at \(t=0\) on the positive external path with one middle branch is \((1-\sum c_i+3c_j)/2>0\). No nonzero zero of the defect is allowed.

Set \(b=c_1,\ p=c_n\). At \(t=6,\ x=3\) the all-lower test gives \(\sum Z(6c_i)>0\), hence \(b>0\). Put \(T=6/b\). Necessarily \(Tp>-H\). Otherwise the last lower and middle branches meet at \(t=-H/p\le T\), contradicting the preceding strict signs. In particular every lower branch exists through \(T\). The necessary inequalities are
\[
 \begin{aligned}
 R(t)&=1+\sum_i Z(tc_i)-Z(t)>0&& (0<t\le T),\\
 R(t)&<1+W(tp)+Z(tp)&& (0<t\le T,\ |tp|\le H),\\
 0&<-\sum_{i=1}^4 W(6c_i)+\sum_{i>4} L(6c_i). \end{aligned}\tag{1}
\]
The last test uses four middle branches at the negative face. It implies \(c_4>0\). Otherwise the last sum is nonpositive, \(W(6b)\ge6b\), and each of the other three possible gains is at most \(3Hb/2\), by \(|W(v)|\le3|v|/2\).

## 2. Excluding a late middle branch for all \(n\ge33\)

Since \(T>54\sqrt3>93\), the first test at \(t=24\) gives \(\sum_i Z(24c_i)>1\). By convexity and monotonicity of \(P\) on its increasing branch,
\[
                 \sum c_i> nP(1/n)/24 > 1/12 .                 \tag{2}
\]
Suppose \(Tp\ge H\). Put \(\tau=H/p\le T\), \(d=Z(H)=2/\sqrt3-1\), \(X=2+Z(\tau)\), and \(k=(6-H)/(1-d)\). At \(\tau\) all \(u_i=Z(\tau c_i)\) lie in \([d,1]\) and the upper test gives \(\sum u_i<X-3+\sqrt3\). Consequently \(X>X_0=3-\sqrt3+nd\), and the secant of \(P\) gives
\[
 \sum c_i\le\frac{nH+k(X-X_0)}{g(X)}\le \frac{nH}{g(X_0)}.
\]
For the last inequality the quotient decreases. At \(X_0\), \(k g/g'<k(X_0-1)/3<nH\), and the numerator of the derivative then decreases since \(g''>0\). The last strict bound follows from \(0.1547<d<0.155,\ 0.267<2-\sqrt3<0.269,\ 0.384<H<0.385,\ k<6.65\). Also \(nH/g(X_0)\) decreases in \(n\) since \(nd>(X_0-1)/3\). At \(n=33\), \(g(X_0)>149\) gives \(33H/g(X_0)<2.09/24<nP(1/n)/24\). At \(n=34\), \(g(X_0)>163\) gives \(34H/g(X_0)<1/12\). This contradicts (2) throughout. In particular **no equal passive negative direction can be missed for any \(n\ge33\)**.

## 3. Covering all lines for \(33\le n\le48\)

Here \(93<T<72n\le3456\) by (2). We have \(-H<Tp<H\). Set
\[
 u_i=Z(Tc_i),\quad r=u_n,\quad z=u_4,\quad
 a=9/125,\quad d=13/20,\quad f_j(u)=Z(jP(u)).
\]
In this section \(d\) is the new time fraction. Then \(u_1=1,\ 0<z\le1,\ -1+1/\sqrt3<r<2/\sqrt3-1\). The four necessary positive quantities are the last line of (1) divided by \(b\), \(R(aT)\), \(R(T)\), and \(1+W(dTp)+Z(dTp)-R(dT)\). Multiply them by \(A,m,v,1\) respectively, all nonnegative. Their sum equals
\[
 C(T)+D(r)+G(1)+\sum_{i=2}^{4}G(u_i)+\sum_{i=5}^n F(u_i),       \tag{3}
\]
where
\[
\begin{aligned}
 C(T)&= Z(dT)-1-m[Z(aT)-1]-v[Z(T)-1],\\
 D(r)&=1+W(dP(r))+Z(dP(r)),\\
 B(u)&=m f_a(u)+vu-f_d(u),\\
 F(u)&=B(u)+ A L(bP(u))/b,\\
 G(u)&=B(u)- A W(bP(u))/b .
\end{aligned}
\]
The certificate makes (3) strictly negative on each closed box in \((T,r,z)\) covering the stated ranges, using different nonnegative weights on different boxes. On a box \([\ell,h]\times[r_0,r_1]\times[z_0,z_1]\) take upper bounds for \(C\) and \(G(1)\), use \(D(r_1)\), and replace the two sums by
\[
       3 \sup_{[z_0,1]}G + \max(29F_*,44F_*),\qquad
       F_*=\sup_{[r_0,z_1]} F.                                \tag{4}
\]
Boxes with \(r_0>z_1\) are empty and are the only ones skipped. The use of both 29 and 44 handles either sign. No assumptions on the distribution of the intermediate coordinates are needed.

### Bounds checked by the integer verifier

[chart.py](chart.py) uses a grid of spacing \(1/J,\ J=1024\), and integers scaled by \(2^{40}\). For each smooth function a bound \(f''\ge-K\) gives the upper estimate by its endpoint chord plus \(K\) times the squared interval length divided by eight. Apply this componentwise at common grid knots and add with nonnegative weights. Taking the maximum over knot rows then bounds the entire interval.

* \(C\) uses just the two time endpoints. Negative multiples of \(Z\) are convex. For \(y=1+Z(dT)>3\), \(|(Z(dT))''|=6d^2y/(3y^2-1)^3\le1/(4T^{5/3})\) since \(3y^2-1\ge26y^2/9,\ y^3>dT\). Thus the error \((h-\ell)^2/(2\ell^2)\) suffices as \(\ell<4096\).
* \(f_a\) is convex. For \(u>0\) implicit differentiation reduces this to increase of \(P''P/(P')^2=6x(x-1)/(3x-1)^2\) with \(x=(1+u)^2\), since \(0<f_a(u)<u\). For \(-433/J\le u\le0\), \(P''(u)>3,\ |P'(u)|\le2,\ P'(f_a)>1,\ P''(f_a)\le6\), giving the same conclusion from \(P'(f_a)f_a''=aP''(u)-P''(f_a)(f_a')^2\). This covers the slight extension past the left critical point. Also \(f_d>-1/6\), by \(P(-1/6)<-dH\), so \(f_d''\le12d/P'(f_d)<8\). The error for \(-f_d\) is at most \(J^{-2}\).
* For each fixed admissible \(b\), \(L(bP(u))/b\) is convex in \(u\). At each knot it increases weakly with \(b\) by convexity and \(L(0)=0\), even for negative \(P(u)\). Use \(b=6/\ell\) where defined. If \(6P(u)/\ell\ge H\) use \(L(v)/v\le L(H)/H<11/10\) for \(0<v\le H\). This last replacement is only an upper bound at the knot.
* For \(u\ge0\), \(-W(bP(u))/b\le-P(u)-(6/h)^2P(u)^3\), since \(W(t)=t+W(t)^3\). The right side has second derivative at least \(-40\) on \([0,1]\), using \(P\le6,\ P'\le11,\ P''\le12,\ h\ge93\). Add the error \(5J^{-2}\). The same safe bound at \(u=1\) is used for the fixed first coordinate.
* \(D\) increases throughout the true range up to the enlarged right endpoint \(159/J\). The smallest grid endpoint \(-433/J\) lies just below the lower critical point, but any upper endpoint \(r_1\) is at least \(-432/J\) where monotonicity applies.

[verify.py](verify.py) reconstructs the partitions, scans all knot rows and checks strict negativity using integers. [weights.z](weights.z) contains only split decisions and three unsigned weight numerators per accepted rectangle. It is generated by [search.py](search.py), whose floating-point suggestions are unnecessary for replay. The verifier checks 77 time intervals and 4,360 rectangles. Its worst certified upper bound is at most \(-24163457499213205/2^{80}\). Thus the missed line is impossible in every dimension 33 through 48.

## 4. A single obstruction for all \(n\ge49\)

Use the direction
\[
 (1,-B,(-E)^{[19]},p_0^{[29]},0^{[n-49]}),\qquad
 (B,E,p_0)=10^{-9}(16449207,5325045,765405),
\]
where brackets mean repetition. In [witness.py](witness.py), the integer coefficients B, Q, P are \(10^9\) times \(B,E,p_0\) respectively.

* **Inside \(0\le x\le2\).** At \(|t|\le H\), every passive branch differs from its starting index by at most \(2|t c_i|\), directly from the three inverse formulas. The total change is less than \(|t|/3\). For \(K=1,2,3\) this cannot offset \(x-(3-K)\) since \(|g(x)|\le2|x-(3-K)|\) on this interval. For other \(K\) the gap is at least one.
* **At \(-1\le x<0\).** Write \(s=-t\in(0,6]\), so \(x=-Z(s)\) and \(Z(s)\ge s/6\). With \(K\le3\), the total passive increase is bounded above by \([3(B+19E)/5+2\cdot29p_0]s<s/6\). Indeed \(L(v)\le3v/5,\ Z(v)\le v/2\) for \(0\le v\le1/10\), and \(|W(v)|\le2|v|\). With \(K\ge4\) the minimum is attained with the first four passive coordinates on middle branches and the others lower. To see it, put \(d(v)=M(v)-L(v)\), decreasing for \(-H<v<H\). The two successive costs of increasing a starting index are \(d(v),d(-v)\). The four cheapest available costs are \(d(Bs)\) and three copies of \(d(Es)\) since \(p_0<E<B\). The minimum defect is
\[
 1-Z(s)-W(Bs)-3W(Es)+16L(Es)+29L(-p_0s).
\]
For \(0\le v\le1/25\), \(L(v)<1/40\) and \(g^\prime(L(v))>5/3\). The minimum defect decreases, because \(Z'(s)\ge1/11,\ L'(Es)\le3/5\) for \(Es\le1/25\), and \(16E\cdot3/5<1/11\). At 6 it is greater than \(5.45\cdot10^{-6}\).
* **At \(x>2\).** The coefficient \(B\) forces \(t\le6/B\) by \(y_i\ge-1\). All lower branches exist since \(6p_0/B<3/10<H\). If at least one passive coordinate differs from the lower branch, the additional sum is at least \(1-W(p_0t)+Z(-p_0t)\), by the same cost comparison, ignoring positions with a unique root. Thus it suffices to check
\[
 \begin{aligned}
 1+Z(Bt)+19Z(Et)+29Z(-p_0t)-Z(t)&>0,\\
 Z(t)-W(p_0t)-Z(Bt)-19Z(Et)-28Z(-p_0t)&>0.
 \end{aligned}
\]
For \(0<t\le1\) use \(t/4\le Z(t)\le t/2,\ L(p_0t)\le p_0t,\ W(p_0t)\le2p_0t\). On \([1,6/B]\), [witness.py](witness.py) proves both by splitting intervals and evaluating each monotone summand at the worse endpoint, with exact integer bracketing. The 6,974 accepted intervals include both endpoints and have lower bounds at least \(8928/10^{12}\).

The zero entries merely supply additional constant roots \(0,1,2\), already covered by the same bounds. The direction is therefore missed in every dimension \(n\ge49\).

## 5. Separate direct check of \(11\le n\le32\)

Use \(c_i=b\) with the three rational choices of CUBIC-RANGE line 7. The internal argument of §4 applies with displacement at most \(1.1 n b |t|<|t|/2\), because \(bH<0.013\) and each inverse displacement is at most \(1.1|bt|\) there. On the negative branch let \(s=-t\). With \(K\le3\), the largest sum uses one middle and one upper branch (their sum with a lower branch is 3). The defect is at most \((n-3)L(bs)-Z(s)<0\) by convexity, concavity and \((n-3)L(6b)<1\). The last inequality follows by evaluating \(g(1/(n-3))>6b\).

With \(K\ge4\), use four middle branches as in §4. Put \(w=W(bs)/2,\ v=1-\sqrt{1-3w^2}\). The minimum defect is \(1-Z(s)+(n-12)w+(n-4)v\), positive for \(n\ge12\). For \(n=11\), \(0<w\le1/10,\ s=(125/2)w(1-4w^2)\). Use \(1-Z(s)\ge(6-s)/11,\ v\ge3w^2/2\). The resulting lower bound \((6-s)/11-w+21w^2/2\) decreases on this interval to \(1/200>0\).

On the positive branch the required inequalities are \(1+nZ(bt)-Z(t)>0\) through \(t=6/b\) and \(Z(t)+W(bt)-(n-1)Z(bt)>0\) through \(t=H/b\). Beyond the latter bound only the lower root exists. For \(0<t\le1\) use \(t/4\le Z(t)\le t/2\). [uniform.py](uniform.py) checks the remainder by 1,018 interval bounds using only monotonicity and integer bracketing. For the second test it extends \(bt\) up to \(0.385\), replacing \(W\) by the lower bound obtained by truncating the inverse at \(0.57<1/\sqrt3\). This proof uses neither Sturm nor interpolation.

## Reproduction

From this folder run

    nice -n 15 python3 -IBS verify.py
    nice -n 15 python3 -IBS witness.py
    nice -n 15 python3 -IBS uniform.py

All three use standard-library integer arithmetic. The first is a proof over boxes in three real variables, and the other two cover continuous parameter intervals. See verify.log, witness2.log, uniform.log and environment.log. Only the first needs the stored weights. The supplementary [check_rows.py](check_rows.py) checks every generated knot row directly by polynomial substitution, independently of the inverse bisections. check_rows.log records all 112,266 knot checks. The optional generator search.py regenerates those weights in its own folder. The mathematical reductions above are essential. This is a computer-assisted proof, with no claim of formalization, sharp point-count minimality, or robustness to perturbations.
