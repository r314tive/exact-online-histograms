# Explicit threshold D ≥ 6 in ONE-UNIT.md

The asymptotic proof in ONE-UNIT.md is sound in its stated range. The following change gives an elementary explicit threshold **D ≥ 6 for every n ≥ 2**. The key is to stop the auxiliary path at a total increment of exactly one, in place of stopping the passive sum at one half. This avoids all large-degree asymptotics. For \(n=2\) use the immediate planar argument in CYCLIC.md §2, so suppose \(n\ge3\).

Keep the notation and kernel of ONE-UNIT.md 11–18. Put \(k=D-2\ge4\). On the symmetric interval \([-T,T]\) use the branch of \(x_j\) from 2, the branch of \(x_i\) from k, and branches from zero on every other coordinate. Denote the latter coordinates by y and their sum by Y. Set
\[
 u=x_i-k,\qquad v=x_j-2,\qquad \delta=S-D=u+v+Y .
\]
If \(\delta<1\) on the entire interval, the ordinary joined path stays in \(S<D+2\), since the second moving branch in \([2,3]\) adds at most one. Otherwise choose a first hit \(\delta(t_0)=1\) by increasing absolute parameter, admitting either sign. Then \(\delta\le1\) for \(|t|\le |t_0|\).

## Sharp enough elementary bounds

The moving maximum satisfies
\[
 B\le \frac{75}{128}(k-1)! .
\]
Indeed \(B_6=225/64\) by reflection about \(5/2\) and Rolle, and \(B_{D+1}\le(D-2)B_D\). For all allowed t,
\[
 |y|<\eta=\frac2{3k(k+1)}\le\frac1{30},\qquad
 -\frac14<u<\frac3{5k},\qquad -\frac12<v\le\frac12.
\]
To see the first bound, \(p(y)=g(y)/g'(0)=y\prod_{r=1}^{k+1}(1-y/r)\) has \(p(\eta)\ge\eta(1-\eta H_{k+1})>3/[5k(k+1)]\), where \(H_s=\sum_{r=1}^s1/r\) and \(\eta H_{k+1}\le H_5/30<1/10\). The negative endpoint has larger modulus. Reflecting \(x_i\) gives the branch from 1. At \(1+1/4\) and \(2-1/2\) the moduli already exceed B for \(D=6\) (respectively \(17325/4096\) and \(315/64\)), and adding a root multiplies them by more than \(D-2\). At \(1-w\) for \(w=3/(5k)\), the modulus divided by \(k!\) is
\[
 w(1-w)\prod_{\ell=1}^k(1+w/\ell)
 \ge w(1-w)(1+2w)\ge w> B/k!.
\]
The right critical point from 2 is at most \(5/2\), by the logarithmic derivative there, zero for \(D=6\) and negative thereafter. The two harmonic quotients \(H_{k+1}/(k(k+1))\) and \(H_{k-1}/(k(k+1))\) decrease for \(k\ge4\).

Write \(+\) and \(-\) for \(t_0,-t_0\). The two shifts \(u_+,u_-\) have opposite weak signs, and likewise \(v_+,v_-\). Thus
\[
 \sum (y_+^2+y_-^2)\le Y_++Y_-\le2+1/4+1/2=11/4,
 \qquad -7/4\le\delta_-\le1 .
\]
The first inequality is the cancellation \(y-p(y)\ge y^2\) of ONE-UNIT.md 39, and the last bound follows from \(\delta_+=1\) and \(Y_++Y_-\ge0\). Consequently the two binomial terms in h sum to at least \(1-1/D\). For \(\delta\in[-7/4,-1]\) the binomial is nonnegative, and on \([-1,0]\) it is at least \(-1/D\) by the product formula.

## Bound the sum of all error terms at both times

Write \(P_l=\binom{x_l}k\binom{x_{l+1}}2\). For a passive coordinate,
\[
 \left|\binom yk\right|\le \frac{16}{15k}|y|,\qquad
 \left|\binom y2\right|\le\frac{31}{60}|y|.
\]
For the former use \(\prod_{r=1}^{k-1}(1+\eta/r)\le(1-\eta H_{k-1})^{-1}\le16/15\), since \(\eta H_{k-1}\le H_3/30<1/16\).

* For \(P_i\) at the two times together the bound is \(229/64\). The first factors are at most \(11/8\), and at most one exceeds 1, since \(\binom{k+u}k\le\exp(3H_k/(5k))\le\exp(5/16)<11/8\). The second factors are at most \(15/8\) and at most one exceeds 1. Pairing the larger bounds gives \(1+(11/8)(15/8)\).
* For \(P_{i-1}\), each term is at most \(16\eta\binom{k+1}2/(15k)\le4/45\). Together they cost at most \(8/45\).
* For \(P_j\) one has \(|\binom{x_j}k|\le|\binom{x_j}4|\le15/128\) on \([3/2,5/2]\), by bounding the four factors separately. The second factor is at most \(31/1800\), for a combined cost at most \(31/7680\).
* The remaining terms together cost at most \((16/60)(31/60)(11/4)\) by \(|yy'|\le(y^2+y'^2)/2\) and the displayed sum-of-squares bound.

Hence
\[
 \sum_l\bigl(|P_l(t_0)|+|P_l(-t_0)|\bigr)
 \le\frac{229}{64}+\frac8{45}+\frac{31}{7680}
       +\frac{16}{60}\frac{31}{60}\frac{11}4
 <\frac{25}6\le(D-1)(1-1/D).
\]
Thus \(h(t_0)+h(-t_0)>0\). Since \(h(0)<0\) on this auxiliary path, at least one of the opposite parameter intervals gives a zero of \(h-tb\) away from zero. The chart and vertical direction are exactly as in ONE-UNIT.md. The proof covers all ties.
