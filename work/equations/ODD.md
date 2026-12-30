# The counting endpoint works in all sufficiently large odd degrees

**Theorem.** For all sufficiently large odd D, uniformly for **every** \(n\ge2\), the common-denominator minimum of \(N=\binom{n+D}n-n-1\) distinct interior nodes requiring \(n+1\) equations is exactly \(n+D+1\). This is an existence result with an absolute threshold. It makes no claim for small odd D.

Put \(m=n+1,\ Q=n+D+1,\ x_i=Qq_i-1\) in all m barycentric coordinates. Then \(\sum x_i=D\), and the region \(x_i>-1\) is the open simplex. Take the nonnegative integer points on this hyperplane, omitting precisely the m pure vertices \(D e_i\). There are N, all strictly inside. By cardinal interpolation using \(\prod_i\binom{x_i}{\alpha_i}\), \(|\alpha|=D\), their degree-D kernel has basis \(p(x_i)\), with
\[
 p(x)=\frac{\prod_{i=0}^{D-1}(x-i)}{(D-1)!}
     = x\prod_{i=1}^{D-1}(1-x/i) .
\]
This uses odd D. The listed points are exactly the common zeros, even in the full affine hyperplane. Each is simple, and the leading powers exclude points at infinity. Counting excludes smaller common denominators. To prove necessity it suffices to realize every nonzero vector a up to scale: solve \(p(x_l)=t a_l\) for \(1\le l\le m\), with \(t\ne0,\ \sum x_l=D,\ x_l>-1\).

Normalize \(a_1=1,\ |a_l|\le1\) and assume no such t exists. Use \(C_k=\binom{D-1}k\), so that the local inverse at a root k has derivative \((-1)^k C_k\) at zero. Also \(p(D-1-x)=-p(x)\). Write \(M_k=\max_{[k,k+1]}|p|\) for \(0\le k<D-1\). Every finite gap has precisely one critical point. The branches on its two halves are continuous including the critical endpoint.

## 1. Two comparable components

Suppose, after permuting the other coordinates, \(a_2=\varepsilon\rho,\ \varepsilon=\pm1,\ D^{-5}\le\rho\le1\). We shall find five consecutive indices i, with \(j=i+h\) for one fixed nonnegative integer h, so that
\[
 \varepsilon(-1)^h=-1,\qquad
 \frac{M_j}{M_{i-1}}\le\rho\le\frac{M_{j-1}}{M_i}.                 \tag{1}
\]
We also require \(0.35D<i\le j<0.42D\). Put \(s=D-i-j\), so that \(0.16D<s<0.30D\).

Here are details on choosing the five indices. For \(k/D\) in a compact subinterval of \((0,1)\),
\[
 \log(M_{k-1}/M_k)=\log((D-k)/k)+O(1/D).
\]
Indeed \(|p(u+1)/p(u)|=(u+1)/(D-1-u)\) on the previous gap, giving both bounds. Put \(L=-\log\rho\). If \(\varepsilon=1\) and \(L\le1/2\), take \(h=1\) and choose \(i\) within 5 of \(D/(1+\exp(1/2))\). The right bound in (1) is exactly 1 and the left tends to \(e^{-1}\). If \(\varepsilon=-1,\ L\le 0.4\), take \(h=0\) at the same location. The ratios tend to \(e^{-1/2},e^{1/2}\).

Otherwise choose h of the required parity with
\[
                 0.44(h-1)+0.03\le L\le0.56(h+1)-0.03 .
\]
For positive sign these intervals with \(h=1,3,\ldots\) overlap, starting at \(0.03\). For negative sign use \(h=0,2,\ldots\), which also overlap. We can insist on \(h\ge1\) outside the two initial cases except for negative sign and \(0.4<L<0.47\), when \(h=0\) at the same location still works. We have \(h=O(\log D)\). Choose \(u\in[0.44,0.56]\) such that
\[
                   (h-1)u+0.02\le L\le(h+1)u-0.02 .
\]
Such a u exists since the intervals in L vary continuously and have positive length. For five consecutive integers i within 5 of \(D/(1+\exp u)\) the negative logarithms of the ratios in (1) are \((h+1)u\) and \((h-1)u\), up to a uniform \(O((1+h)^2/D)=o(1)\). This proves (1), with the required ranges because \(1/(1+\exp u)\) is between 0.36 and 0.40.

Take the initial tuple \((i,j,s,0,\ldots,0)\), and let
\[
 d_i=(-1)^i(C_i-\rho C_j)+\varepsilon C_s a_3+\sum_{l\ge4}a_l
\]
be the derivative at zero of the sum defect \(\sum x_l-D\), with the indicated inverse branches. Here \((-1)^s=-(-1)^h=\varepsilon\), with parity fixed as i varies. Start by moving coordinate 1 through its upper gap \([i,i+1]\). Coordinate 2 moves into the lower gap at j because the two starting slopes have opposite signs. Its required capacity is \(\rho M_i\le M_{j-1}\). All remaining roots have either incident capacity sufficient, since their indices are smaller, their absolute coefficients at most one, and these maxima decrease on the indicated range by the same ratio estimate. More explicitly \(M_s,M_{s-1},M_0\) exceed both \(M_i\) and \(M_j/\rho\) by (1) and the decreasing maxima through \(i-1\). Exterior branches at zero stay above \(-1\) since \(|p(-1)|=D>M_0\). Return the fixed branches to their starting roots as the moving coordinate finishes traversing its gap.

At the end of this path the defect is +1. It cannot vanish in the interior since \(t\ne0\) there. Thus it is positive just after the start, forcing \((-1)^i d_i\ge0\). Now move coordinate 2 through its upper gap. Coordinate 1 moves into its lower gap by the first inequality of (1). The sign of t is reversed, and the terminal defect is again +1. Thus \(d_i=0\). All ties are allowed in this argument.

This would give five consecutive identities
\[
 (-1)^i(C_i-\rho C_{i+h})= -\varepsilon C_{D-2i-h} a_3-\sum_{l\ge4}a_l .       \tag{2}
\]
The right side is monotone. If \(h>0\), \(C_i/C_{i+h}\) is strictly increasing with i. Thus the sequence inside parentheses on the left changes sign at most once and vanishes at most once. Thus the five terms on the left have at least two sign changes even after ignoring zeros. Indeed with no zero at most one of the four adjacent pairs fails to alternate. With one zero at least two adjacent pairs remain and both alternate. This contradicts monotonicity. For \(h=0,\rho<1\) the same contradiction follows immediately.

In the last possibility \(h=0,\rho=1\), necessarily \(a_2=-1\). Then (2) forces \(a_3=0\). Any index beyond the first two could have occupied position 3, so all those components vanish. But we can now take a nonintegral \(x_1\) in \((0,1)\), \(x_2=D-1-x_1,\ x_3=1\), and all other coordinates zero. This realizes the requested line.

## 2. One component dominates

It remains to consider \(\mu=\max_{l>1}|a_l|<D^{-5}\). Write \(X(v)\) for the inverse of p through zero on the increasing branch, and \(X_k(v)\) for the local branch through root k. Let
\[
  \sigma=\sum_{l>1}a_l,\quad V=\sum_{l>1}a_l^2,\quad
  R(t)=\sum_{l>1}X(a_l t),\quad H=\sum_{k=1}^{D-1}1/k .
\]
Put \(U=p(D+1)=D(D+1)\). For \(|v|\le 2U D^{-5}\) we have uniformly
\[
 X(v)=v+Hv^2+O(H^2 |v|^3),\qquad X(v)\ge v,\qquad
 X_k(v)=k+O(D^2 |v|)\quad(k=1,2,D-2,D-1).                   \tag{3}
\]
To see this, expand the product at zero for \(|x|\le 5U D^{-5}\). The sum of the absolute values of terms of order at least two in the product after x is at most \((H|x|)^2\exp(H|x|)\). The resulting \(p(x)=x-Hx^2+O(H^2|x|^3)\) is strictly increasing there by the logarithmic derivative, and covers the required v interval. Also \(p(x)\le x\) for \(-1\le x\le1\). Inverting gives (3). For the other roots expand at k in \(|x-k|\le 2 C_k |v|\). The product after its linear term differs from one by \(O(H C_k|v|)=o(1)\). The derivative has the same sign as the linear term throughout by the product rule. This gives the indicated branches for the full range.

If \(\sigma\le-5/4\), take all coordinates on their branches through zero and move t down to \(-9D/10\). The first coordinate stays above \(-1\), and the sum at the end is at least \(-1+9D/8>D\). Its initial value was 0. This contradicts the hypothesis. Thus \(\sigma>-5/4\).

Take \(\xi=1/(2\log D)\), \(v_*=p(\xi)\). The inverse from 0 satisfies \(X(v_*)=\xi\), since \(p'/p=1/x-\sum_{j=1}^{D-1}(j-x)^{-1}>0\) on \(0<x\le\xi\) for large D. Also \(\xi/v_*\to \sqrt{e}>3/2\), by the product formula. Start at coordinate 1 equal to zero, two other coordinates at \(D-1,1\) respectively, and the rest zero. At \(v_*\) the sum defect is at least
\[
 \xi+\sigma v_* -O(D^2\mu v_*)>0
\]
by (3). The derivative at zero must therefore be nonnegative. It equals
\[
                 1+\sigma-D a_k
\]
when k is the index of the coordinate starting at 1. This holds for every \(k>1\), since \(m\ge3\).

For at least one k the derivative is strictly positive. Otherwise all \(a_k,\ k>1\) equal \(c\) with \(1+(n-D)c=0\). Since \(|c|<D^{-5}\) and \(n\ge2\), this forces \(n>D,\ c<0\). Now start the two other coordinates at \(D-2,2\). The same endpoint estimate holds, but the derivative is \(1+\sigma-Dc+(C_2-1)c<0\), impossible.

Fix a k with strict positivity, and now take the first coordinate on the right exterior branch \(Z(t)=D-1-X(-t)\), for \(0\le t\le2U\), interpreting X on its whole negative ray. Thus \(D-1\le Z(t)<D+2\) by evaluating p at \(D+2\). Use two choices for the remaining coordinates. If all start at 0, the initial defect is \(-1\), and it stays negative. If coordinate k starts at 1, all others at zero, the initial defect is zero with strictly positive derivative \(1+\sigma-Da_k\), and the defect stays positive for all \(t>0\). Therefore
\[
   Z(t)+R(t)<D<Z(t)+R(t)+X_1(a_k t)-X(a_k t)
       \qquad(0<t\le2U).
\]
The right correction is \(1+o(1)\) uniformly by (3). In particular R is absolutely bounded on this interval, independently of n.

The uniform expansion
\[
 R(t)=\sigma t+HVt^2+O(H^2\mu V |t|^3)
\]
has error \(o(HV t^2)\) when \(V>0\), with exact zero error otherwise. Using \(R(2U)-2R(U)\) gives \(HVU^2=O(1)\), and then \(\sigma U=O(1)\). Thus \(R(t)=o(1)\) whenever \(t=o(U)\) in this interval. Take \(t=p(D+1/2)\). The ratio
\[
 \frac{t}{U}=\prod_{j=2}^{D+1}(1-1/(2j))
\]
tends to zero. But \(Z(t)=D+1/2\), contradicting \(Z(t)+R(t)<D\). This finishes the proof. All estimates were uniform in the number of coordinates. The argument also covers exact zeros among the prescribed direction entries.
