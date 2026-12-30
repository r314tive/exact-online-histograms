# Elementary cyclic grids with an additive common-denominator bound

This is the preferred proof for degrees at least three. In combination with EXACT-2.md it gives
\[
  \boxed{Q_{\min}(n,D)=n+D+O(1)}
\]
uniformly on the sharp range, hence leading constant one in every limit. The class of configurations and the lower bound \(n+D+1\) are exactly as in REVIEW.md. The construction below gives \(Q=n+D+35\) for \(n\ge3,D\ge3\) except \((3,4)\), and \(Q=n+D+2\) for \(n=2,D\ge6\). It uses the ordinary integer grid on **every** axis, only elementary polynomials and a two-time intermediate-value argument. There is no exceptional prime or beta integral. The remaining fixed cases are discussed at the end.

## 1. Exchange n nodes

Take cyclic indices \(i\) modulo n and \(g_i=g(x_i)\), where \(g(u)=\prod_{j=0}^{D-1}(u-j)\). Put \(S=\sum x_i\) and
\[
 h=\binom{S-1}{D}-\frac1{D-1}\sum_{i=1}^n p_i(x),\qquad
 p_i(x)=\prod_j\binom{x_j}{(\alpha_i)_j}.
\]
All binomials here denote falling-factorial polynomials. Write \(e_i\) for unit vectors, and use the following choices.

| Range | \(\alpha_i\) | \(\beta_i\) | \(\gamma_i\) |
| --- | --- | --- | --- |
| \(D=3,\ n\ge3\) | \(2e_i+e_{i+1}\) | \(\alpha_i+e_{i+1}\) | \(\alpha_i+e_{i+2}\) |
| \(D=4,\ n\ge4\) | \(2e_i+e_{i+1}+e_{i+2}\) | \(\alpha_i+e_i\) | \(\alpha_i+e_{i+1}\) |
| \(D\ge5,\ n\ge3\), or \(D\ge6,\ n=2\) | \((D-2)e_i+2e_{i+1}\) | \(\alpha_i+e_i\) | \(\alpha_i+e_{i+1}\) |

In the grid \(\{0,\ldots,D-1\}^n\) start with all points of total 1 through D. Delete the n points \(\alpha_i\) and insert the n points \(\beta_i\), keeping the count \(N=\binom{n+D}n-n-1\).

At totals at most D, \(p_i\) is the cardinal function of \(\alpha_i\). At total \(D+1\) at most one \(p_i\) is nonzero. Indeed two distinct \(\alpha\)'s have componentwise maximum of total at least \(D+2\). For cubics two directed adjacent pairs are never reciprocal, for quartics the consecutive triples have distinct supports, and for \(D\ge5\) different large coordinates require at least \(2(D-2)+2\) in the adjacent case when \(n\ge3\), or \(2(D-2)>D+1\) if \(n=2,D\ge6\). In each row the unique possible value \(D-1\) occurs just at \(\beta_i\). At the other neighbors values are strictly smaller. Consequently the grid zeros through total \(D+1\) are exactly the stated nodes, and
\[
               h(\alpha_i)=-1/(D-1)<0<h(\gamma_i).
\]
The deleted-to-inserted evaluation block of the \(p_i\) is \((D-1)I_n\). Thus the original triangular independence of the evaluations is preserved by the exchange.

There are no further grid zeros. For \(D\ge5,S\ge D+2\), Vandermonde gives \(\sum p_i\le\binom SD<(D-1)\binom{S-1}D\). For \(D=4\) the same comparison is strict beyond 6. At \(S=6\) the sum is strictly below \(\binom64\), since a submultiset of size four of type other than \(2+1+1\) exists. If some entry is 3 take that and another unit, if two are at least 2 take two pairs, and otherwise take four distinct units. For \(D=3\), the sum is \(\sum_{x_i=2}x_{i+1}\le S<2\binom{S-1}3\) for \(S\ge5\).

As usual the coordinate polynomials have invertible diagonal derivative on the grid and rule out points at infinity. Together with h they form a kernel basis by dimension and h is nonzero at the origin.

## 2. Signs and inverse branches

Every axis occurs as the coordinate that changes from \(\alpha_i\) to \(\gamma_i\). Use that edge for the moving axis. The chosen ordinary gap is \([0,1]\) for cubics, \([1,2]\) for quartics and \([2,3]\) for \(D\ge5\). Denote its maximum of \(|g|\) by B. All fixed roots at either end of any edge have both incident capacities at least B, except that no capacity comparison is needed for the moving axis itself. This follows by reflection and
\[
 \left|g(u+1)/g(u)\right|=(u+1)/(D-1-u).
\]
For \(D\ge5\) the fixed roots on the selected edge are 0 and \(D-2\), the latter reflected from 1. The roots \(0,1,2,D-2,D-1\) also allow both signs with capacity B, even in ties. For \(D=3,4\) the moving gap has smallest maximum among all gaps. On any required exterior branch the coordinate remains strictly between \(-1\) and D, since \(|g(-1)|=|g(D)|=D!>B\).

For a nonvertical direction \((a,b)\), choose a largest \(|a_j|\) and put \(T=B/|a_j|\). While the jth coordinate traverses its edge, use the inverse branches from the indicated fixed roots solving \(g(x_l)=ta_l\), where \(t=g(x_j)/a_j\). They return to the same roots at the second endpoint. One-sided inverse branches are continuous at a critical value, so equality and multiple ties cause no difficulty. The endpoint signs of \(h-tb\) are opposite, and every interior zero has \(t\ne0\). The only remaining issue is the upper bound on S in the simplex chart.

In the plane there are no other coordinates besides the moving one and the one fixed from \(D-2\). Thus \(S\le3+(D-1)=D+2\), with strict inequality since the fixed branch never reaches the next root. Hence \(Q=n+D+2,\ q_i=(x_i+1)/Q\), with one final coordinate by subtraction, already works.

## 3. Bound the total independently of n

For \(n\ge3\), designate the coordinates \(i,i+1,i+2\) of the chosen edge. Write \(Y(t)\) for the sum of all other coordinates, on the branches starting from root 0. They are defined on \([-T,T]\). Each is convex as a function of t. Indeed normalize
\[
 p(u)=g(u)/g'(0)=u\prod_{j=1}^{D-1}(1-u/j).
\]
Its derivative is a positive constant times a product of positive decreasing linear factors to the left of the first critical point, by Rolle's theorem. Hence p is increasing and concave there. Inversion, continuous extension to the endpoint and affine composition give the claimed convexity. Thus \(Y(0)=0\), \(Y(t)+Y(-t)\ge0\), and \(Y(t/2)\le Y(t)/2\).

If \(Y(t)<30\) throughout \([-T,T]\), the original edge argument works since the three designated coordinates sum to at most \(D+4\). Otherwise choose a first hit \(Y(t_0)=30\) in order of increasing absolute parameter, considering both signs. Then \(Y(t)\le30\) for \(|t|\le |t_0|\). At one of \(t_1=\pm t_0/2\) we have \(0\le Y(t_1)\le15\).

On this symmetric interval take two auxiliary paths, still solving \(g(x_l)=ta_l\) for every l. Start the designated coordinates at \(\alpha_i\) on the negative path. For the positive path start at \(\gamma_i\) in degrees 3 and 4, and at \((D-1,1,1)\) in degrees at least 5, with all other roots zero. The latter grid value is exactly 1. These paths exist for both signs by the root comparisons above. On every path the sum of the three designated coordinates is between \(D-3\) and \(D+4\). To see the lower bound, a root 0 stays above −1, root 1 stays between 0 and 2, root 2 between 1 and 3, and roots \(D-2,D-1\) stay in \([D-3,D-1]\) and \([D-2,D]\), respectively. At most one coordinate can exceed 3.

We give an elementary bound on the error term in h. Every nondesignated coordinate y lies in \((-1,1)\) and satisfies \(y-p(y)\ge y^2\), by the factor \(1-y\) and the sign of the other factors. As the sum of the \(p(y)\) is linear in t,
\[
 \sum y(t)^2 \le Y(t)+Y(-t)\le60
\]
where the sum is over the nondesignated coordinates. For any positive integer k one has \(|\binom yk|\le |y|\) on this interval. A term \(p_l\) not involving a designated coordinate therefore has modulus at most \(|y_l y_{l+1}|\), yielding a total at most 60 by the arithmetic-geometric mean inequality. At most nine terms touch designated coordinates. Each has modulus at most \(2D^2\). In degrees 3,4 bound the factors directly by 3. For \(D\ge5\) use \(|\binom u{D-2}|\le1\) on \([-1,3]\), \(|\binom u2|\le3\) there, and both are bounded by \(\binom D2\) on \([-1,D]\), with at most one factor evaluated above 3. These binomial bounds follow from the product formula, or by pairing the distances to the neighboring integers in increasing order. Consequently
\[
      \left|h-\binom{S-1}D\right|\le \frac{18D^2+60}{D-1}\le37D .
\]

At \(t_0\) the first term is at least \(L=\binom{D+26}D\). At \(t_1\) it has modulus at most \(\binom{D+18}D<3L/8\), since \(0\le S\le D+19\) there. The ratio decreases with D and starts at \(1330/3654<3/8\). Also \(L>444D\) since \(L/D\) increases for \(D\ge3\). Thus
\[
                       L-37D>2(3L/8+37D).
\]
If \(|t_0 b|<L-37D\), then \(h-t_0b\) is positive on both auxiliary paths at \(t_0\). Otherwise \(|t_1b|\ge (L-37D)/2\), and \(h-t_1b\) has the same strict sign on both paths at \(t_1\). One of the initial signs is opposite. The intermediate-value theorem yields the desired nonzero parameter.

All paths used now have \(S\le D+34\) and every coordinate strictly exceeds −1. A vertical line is met at the origin. The chart \(q_i=(x_i+1)/(n+D+35)\) works for all these witnesses and the nodes, the latter having total at most \(D+1\). Apply the kernel line criterion at TeX 206–221.

## 4. Remaining fixed cases

The two cases \((3,4),(2,5)\) can be supplied by ADDITIVE.md (or by the draft's original fixed rational examples). For \((2,4),(4,2)\) use the fixed rational examples at TeX 898–938 and 1199–1549. All four cases affect only the absolute additive constant. EXACT-2.md gives the optimal \(n+4\) for \(D=2,n\ge5\).
