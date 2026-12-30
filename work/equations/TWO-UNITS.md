# Two units from the counting bound for large degree

For all sufficiently large D, **uniformly** for every \(n\ge2\),
\[
 n+D+1\le Q_{\min}(n,D)\le n+D+3 .
\]
This sharpens [the first additive proof](ADDITIVE.md). For the midpoint argument it builds on [the independent proof](../ref-denom/ADDITIVE.md), section 3. No effective threshold in D is asserted here. We use exactly \(N=\binom{n+D}n-n-1\) independent interior nodes.

## Grid and columns

Use the notation of ADDITIVE.md, but now set \(K=c=2,\ A=2,\ B=1\). The special roots in interpolation order are
\[
  0,3,4,\ldots,D-1,2,1
\]
and the ordinary roots are \(0,1,\ldots,D-1\). Thus every axis has the **same set** of roots. Keep precisely index sums 1 through D. The physical sums are at most \(D+2\), so use \(q_i=(x_i+1)/(n+D+3)\). The coordinate polynomials are identical. We take the extra equation H from ADDITIVE.md, including the contribution of the full ordinary sum S.

Only the columns 2 and 1 require proof. For integer \(0\le s\le D\),
\[
 |F(2,s)|/P_D(2)=\frac{s+1}{\binom{D}{s}},
 \qquad |F(1,s)|/P_D(1)=\frac1{\binom{D+1}{s}} .
\]
These are the beta identities, with sign \((-1)^s\). In the first ratio, the value \(s+1\) is allowed at \(s=D\). On \(3\le s\le D\) both ratios divided by \(s^2\) tend uniformly to zero. This follows by fixing a lower cutoff for s, using the bound \((s+1)/s^2\) above it and then taking D large for the finitely many remaining s. Consequently uniformly there
\[
 H(t,s)/P_m(t)=-1+s-(t/2)\binom s2+o(1)s^2,\qquad t=1,2.
\]
At 2 this is negative for every \(s\ge3\) in the range, and at 1 negative for \(s\ge5\), for large D. The exact values at 1 for \(s=2,3,4\), divided by \(P_m(1)\), are \(1/2,1/2,1/(D-2)\) respectively.

For \(s=D+1\), formula (1) of ADDITIVE.md gives \((-1)^D F=\sum_{j=0}^D R_j(t)\). This sum diverges logarithmically at \(t=2\), since \(R_j(2)=2/(j+2)\), and is bounded at 1, since \(R_j(1)=2/((j+1)(j+2))\). In contrast (2) is bounded at 2 and asymptotic to \(-D/2\) at 1, so there is no extra zero. For \(s\ge D+2\) the expansion gives \(|F|\ge\binom{s-1}D\). The error bound at 2 is \(O(s^2/D^2)\), and at 1 at most \((1/2+o(1))s^2/D\) uniformly, using \(P_{D-j}(1)=2/(D-j+2)\). Since \(s^2/\binom{s-1}D\) decreases here, neither column has any additional zero. Thus these are the only projective zeros too, all simple, and the kernel has the claimed dimension by triangularity.

## Branches

On the special axis use the moving gap \([1,2]\) and fix ordinary total 3. The signs in columns 1 and 2 are positive and negative respectively. On an ordinary axis move the ordinary total from 4 to 5 with special coordinate initially 1. Use the actual gap \([4,5]\), with every other ordinary coordinate initially zero. For special motion a single ordinary coordinate initially at 3 suffices. The ordinary capacities at 0 and 3 dominate the required moving maximum by the neighboring-gap identity. Both special gaps at 1 suffice as well. In fact the normalized special polynomial is
\[
 G(x)=x(x-1)(x-2)P_m(x),\qquad m=D-3 .
\]
Write \(M_G=\max_{[1,2]}|G|\). On \([1,2]\),
\[
 |G(1+v)|\le C v D^{-1-v},\qquad M_G=O(1/(D\log D)).
\]
For \(x=1-c_1/\log D\) we have \(|G(x)|\) larger than \(M_G\) when the positive constant \(c_1\) is sufficiently large, by \(P_m(x)\asymp D^{-x}\) uniformly around 1. On the right, the first critical point occurs before \(1+2/\log D\) for large D. Indeed the logarithmic derivative of \(|G|\) at that point is \((\log D)/2-\log D+O(1)\), by summing \(1/(r_j-x)\). Therefore the branch out of 1 in either direction satisfies
\[
 |x-1|=O(1/\log D),\qquad P_m(x)\asymp1/D.                    \tag{4}
\]
Every stationary ordinary branch above exists throughout the symmetric interval \([-T,T]\), where \(T=\min_{a_i\ne0}M_i/|a_i|\) uses each moving maximum with its coordinate polynomial scaled in the same way. All ordinary roots used stay in \((-1,5]\). The primary signed paths still join as in the earlier proof.

## A cutoff at a constant independent of degree

For \(n=2\), the coordinate sum is already bounded. Otherwise, designate two ordinary axes including the single one used by the primary paths. Let \(Y(t)\) be the sum of all remaining ordinary branches out of zero. It is convex on \([-T,T]\), with \(Y(0)=0\). Indeed \(p(y)=y\prod_{j=1}^{D-1}(1-y/j)\) is increasing and concave on the interval left of its first critical point, since \(p'\) there is a positive constant times a product of positive decreasing linear polynomials. Its inverse is convex by continuity up to the endpoint, and composing with a linear function preserves convexity.

On the designated pair use auxiliary paths starting from \((2,1)\) and \((2,3)\), with the special branch out of 1 in both. These have strict opposite initial signs. For nonnegative \(Y\le M\), their ordinary sums both satisfy
\[
  1+Y\le S\le 7+Y ,
\]
where M will be an absolute constant. For \(1\le S\le D/2\), uniformly in \(0\le u\le1\), we have
\[
 \left|[z^D] (1-z)^S/(1-uz)\right|\le 2/D \quad(D\ge5).       \tag{5}
\]
Indeed use the Lagrange expansion from the independent proof, obtained by interpolating at the integers 0 through D. It is \((-1)^D/D!\) times the average of \(\prod_{0\le r\le D,\ r\ne j}(S-r)\) with probabilities \(\binom Dj u^{D-j}(1-u)^j\). To bound its magnitude omit the closest integer. For \(k=\lfloor S\rfloor\) the remaining absolute product is at most \((k+1)!(D-k)!\), whether the omitted integer is k or \(k+1\). After division by \(D!\), this is at most \(2/D\) for \(1\le k\le D/2,\ D\ge5\), by the ratio of successive values (check D=5 separately). Thus (5) holds for F too.

In (2) we have \(C_{D-2}=(1-x/2)P_m,\ C_{D-1}=(1-x)(1-x/2)P_m\) and \(P_{D-j}/P_m=1+O(1/D)\) for \(0\le j\le2\). Hence for the special branch (4), absolute constants \(c_2,C_2>0\) give
\[
 |H|\le C_2(1+S^2)/D,\qquad
 H\le -c_2 S^2/D \text{ for } S\ge C_2
\]
throughout \(1\le S\le D/2\) for large D. These follow from (5), since the coefficient of \(\binom S2\) in (2) is \((-1/2+o(1))P_m\), which is strictly negative.

Choose \(0<\lambda<1\) small, then M large, so that \(M>C_2\) and
\[
 C_2(1+(\lambda M+7)^2)<\lambda c_2 M^2 .
\]
Finally take D sufficiently large for all preceding bounds and \(D/2>M+7\). If Y never reaches M in either direction, use the primary joined paths. Otherwise take a first hit \(t_0\) in increasing absolute parameter. At one of \(t_1=\pm\lambda t_0\) we have \(0\le Y(t_1)\le\lambda M\) by convexity. At \(t_0\) both auxiliary values of H are at most \(-c_2 M^2/D\). If \(|t_0 b|<c_2 M^2/D\), both values of \(H-t_0 b\) are negative. Otherwise both values of \(H-t_1 b\) have the sign of \(-t_1 b\). In either case one path has a zero at a nonzero parameter.

All intermediate points used have ordinary sum at most \(M+10\) and special coordinate at most 2. Thus they lie strictly in the chart for sufficiently large D, even if the dimension is unbounded. The origin supplies the vertical direction. This proves the claimed result.
