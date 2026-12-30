# One unit from the counting bound, uniformly in dimension

Use [the elementary cyclic exchange](../ref-denom/CYCLIC.md), first two sections, for \(D\ge6\). The following estimate replaces the cutoff of 30 there. For all sufficiently large D, **uniformly** over \(n\ge2\), we have
\[
                        Q_{\min}(n,D)\le n+D+2 .
\]
This matches the lower bound on counting-grid directions in [the even-degree argument](../ref-denom/LOWER-EVEN.md) wherever that argument applies. The assertion is for \(N=\binom{n+D}n-n-1\) independent interior nodes. No numerical threshold is asserted in this first proof.

## Setup

Put \(g(v)=\prod_{r=0}^{D-1}(v-r),\ B=\max_{[2,3]}|g|\), and take cyclic indices. With \(S=\sum x_i\) use the extra equation
\[
 h=\binom{S-1}{D}-\frac{1}{D-1}\sum_{l=1}^n
                    \binom{x_l}{D-2}\binom{x_{l+1}}2 .
\]
The projective zeros are precisely the exchanged nodes of totals at most \(D+1\), and the degrees, rank and edge signs have already been checked. Use \(q_l=(x_l+1)/(n+D+2)\). It suffices to realize each projective direction off the zeros with \(x_l>-1\) and \(S<D+2\).

Take a direction \((a,b)\) with \(a\ne0\), let \(j=i+1\) be a largest component in modulus, and set \(T=B/|a_j|\). For \(|t|\le T\) all coordinates solve \(g(x_l)=ta_l\), with branches as follows. Coordinate i starts at \(D-2\). Coordinates other than i and j start at 0, and their sum is \(Y(t)\). Coordinate j starts at 2 or at 3 for the primary joined path, with edge \([2,3]\). Alternatively, the branch out of 2 exists on the entire symmetric interval and will be used in the cutoff below. Thus the initial values are negative at the root tuple \(\alpha_i\) having j coordinate 2, and positive at \(\gamma_i\) with j coordinate 3.

## Uniform branch bounds

One has \(B\le 6(D-3)!\), by bounding the three small factors and the remaining product separately. Uniformly for \(|t|\le T\),
\[
 x_i=D-2+O(D^{-1}),\qquad x_l=O(D^{-2})\quad(l\ne i,j).
\]
Indeed by reflection we need only the branches from roots 1 and 0. For \(r=0,1\) the modulus at \(r+u\) is
\[
 |u|\,r!(D-1-r)!\prod_{k\ne r}|1+u/(r-k)|.
\]
For \(u=\pm 20D^{r-2}\) the last product tends to one by the harmonic sum bound, so these points exceed B. On the auxiliary branch from 2 we have \(x_j=2+o(1)\). For any fixed \(0<\epsilon<1/2\), the modulus at \(2-\epsilon\) exceeds B eventually, since relative to \(2!(D-3)!\) its product contains \(\prod_{k=1}^{D-3}(1+\epsilon/k)\) times a positive constant. On the right the first critical point occurs before \(2+\epsilon\), since the logarithmic derivative is negative there for large D by divergence of the harmonic sum. All comparisons are independent of n and a.

## Only half a unit of drift is needed

If \(Y(t)<1/2\) for all \(|t|\le T\), the primary joined path suffices. Throughout it \(x_j\le3\), so \(S\le D+3/2+o(1)<D+2\). Otherwise choose a first hit \(t_0\) of \(1/2\) in order of increasing absolute parameter. For \(|t|\le |t_0|\) we have
\[
 -1/2\le Y(t)\le 1/2,\qquad
 \sum_{l\ne i,j} x_l(t)^2\le Y(t)+Y(-t)\le1 .
\]
Indeed \(p(y)=g(y)/g'(0)=y\prod_{k=1}^{D-1}(1-y/k)\) satisfies \(y-p(y)\ge y^2\) on \((-1,1)\) by the factor \(1-y\) and the sign on either side of zero. The p terms at t and \(-t\) cancel. In particular full convexity is unnecessary.

On the symmetric truncated interval take the auxiliary branch out of 2. Thus \(S=D+Y(t)+o(1)\), and the chart is respected. The sum subtracted in h, **before** division by \(D-1\), is \(O(1)\) uniformly. Indeed the ith term is bounded, since
\[
 \binom{D-2+u}{D-2}=\prod_{k=1}^{D-2}(1+u/k)=1+o(1)
 \quad\text{for } u=O(1/D).
\]
Any other first factor has modulus \(O(D^{-3})\) by the exact identity
\[
 \binom{x_l}{D-2}
 =\frac{g(x_l)}{(D-2)!(x_l-D+2)(x_l-D+1)}
\]
for the bounded coordinates and the bound on B. In particular the term with second index i is \(O(1/D)\), even for \(n=2\). There are at most four terms touching i or j. On all remaining terms use \(|\binom yk|\le |y|\) for \(|y|\le1,\ k\ge1\), and the sum of squares bound. This proves the estimate without a factor n.

At \(t_0\) write \(S=D+\delta\). For all sufficiently large D, \(\delta\in[1/4,3/4]\). Therefore
\[
 \binom{S-1}D=\frac{\delta}{D}\prod_{k=1}^{D-1}(1+\delta/k)
 \ \ge\ \frac{1}{4D}\prod_{k=1}^{D-1}(1+1/(4k)).
\]
At \(-t_0\) the same binomial is at least \(-1/D\), since then \(-1<\delta<1\). The displayed product diverges. Consequently
\[
       (h(t_0)-t_0 b)+(h(-t_0)+t_0 b)>0.
\]
At zero the common starting value was strictly negative. One of the two opposite parameter intervals gives a zero at nonzero parameter, as desired. This argument works for either parity and arbitrarily many ties. The origin supplies the vertical direction.
