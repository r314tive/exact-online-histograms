# A uniform additive bound for a common denominator

For the precise definition and assumptions see REVIEW.md. The draft's counting argument gives \(Q_{\min}\ge n+D+1\). Below I get \(Q_{\min}\le n+D+72\) for \(n\ge3,D\ge3\), and \(Q_{\min}\le n+D+8\) for \(n=2,D\ge5\). Together with BOOLEAN-DENOM.md for \(D=2,n\ge5\) and the two fixed rational examples for \((n,D)=(2,4),(4,2)\), this proves
\[
                        Q_{\min}=n+D+O(1)
\]
uniformly. The implied constant may absorb the two fixed examples. In particular the asymptotic leading constant is one in *every* limit with \(n+D\to\infty\).

## 1. Put the long run of roots on the positive side

Keep the interpolation rule at TeX 657–669, with \(m=D-3\) and ordinary axes \(0,1,\ldots,D-1\). On the special axis use
\[
  0,\quad K+1,\ldots,K+m,\quad A=5,\quad B=3,
  \qquad K=7\quad (K=8\text{ if }D=4).
\]
The exceptional offset at \(D=4\) matters. The unmodified \(K=7,D=4\) would give \(h(B,4)=0\). Retain exactly the indices with sum in \([1,D]\). In the positive chart every node now has coordinate sum at most \(D+K\). The dimension, interpolation and projective simplicity arguments are unchanged if we exclude additional zeros on the product grid.

Let \(s\) be the ordinary total. At index zero the value is \((-1)^D\binom{s-1}D\), including value 1 for \(s=0\). For any early positive index \(1\le j\le m\), the nonzero terms of \(R_j\) alternate strictly as before, since the early roots increase. Thus all terms in \([z^D] (1-z)^s R_j\) have the same sign when \(s+j>D\). For both final roots put
\[
 c_k=c_k(t)=\frac{\binom Kt}{\binom{K+k}t},\qquad
 b_t=\begin{cases}0&t=5\\ 2/5&t=3.\end{cases}
\]
The full extension through \(k=D\) consists of the moments \(c_k=\mathbb E q^k\) of a beta variable with parameters \(K+1-t,t\), by the beta integral or repeated integration by parts. The exact value at \(t=A,B\) is
\[
\begin{aligned}
 h(t,s)&=F_D(s,t)-P_t(s),\\
 F_D(s,t)&=[z^D] (1-z)^s\mathbb E(1-qz)^{-1},\\
 P_t(s)&=c_D-s c_{D-1}+\binom{s}2(c_{D-2}-b_tc_{D-3}).
\end{aligned}
\]
Indeed the truncated special polynomial ends at \(c_{D-3}\) for \(A\), and appends \(2c_{D-3}/5\) for \(B\).

For \(2\le s\le4\) the nonzero cases are
\[
 h(A,3)=-c_m(A),\quad h(A,4)=c_{m-1}(A)-4c_m(A)<0,
\]
\[
 h(B,2)=2c_m(B)/5,\quad h(B,3)=c_m(B)/5,\quad
 h(B,4)=c_{m-1}(B)-8c_m(B)/5<0,
\]
where \(c_{-1}=0\). If \(m>0\), \(K+m\ge9\), which makes both inequalities strict.

For \(5\le s\le D\), exactly
\[
 |F_D|=\mathbb E q^{D-s}(1-q)^s,\qquad
 \frac{|F_D|}{c_D}=\frac{(t)_s}{(K+1-t+D-s)_s},
\]
using rising factorials. At \(A\) the ratio is at most \((s+3)(s+4)/12\), while \(P_A/c_D>(s-1)(s-2)/2\), which is at least this large for \(s\ge5\). For the strict inequality use \(c_{D-2}>c_{D-1}>c_D\) and \(\binom{s}2>s\). At \(B\) the ratio is at most 1, while \(P_B>c_D\). In fact \(2(c_{D-2}-2c_{D-3}/5)>c_{D-1}\), which on writing \(w=K+D-2\ge10\) reduces to \(w^2+w>60\). This proves strict negativity throughout this range.

For integral \(s>D\) expand at \(1-q\) to obtain
\[
 (-1)^D F_D=\sum_{r=0}^D\binom{s-r-1}{D-r}\mathbb E(1-q)^r
 \ \ge\ \binom{s-1}D.
\]
This follows by expanding \((1-qz)^{-1}=\sum_{r\ge0}(-1)^r(1-q)^rz^r/(1-z)^{r+1}\). For odd \(D\) the preceding positive \(P_t(s)\) bounds apply for \(s\ge5\) as well, so \(h<0\).

For even \(D\ge6\) and \(s\ge D+2\),
\[
 \frac{P_t(s)}{\binom{s}2}\le c_{D-2}(t)-b_tc_{D-3}(t)
 \le\frac{126}{(D+5)(D+4)(D+3)}
 <\frac2{D+2}
 \le \frac{\binom{s-1}D}{\binom{s}2}.
\]
The middle estimate at \(B\) uses \(c_{D-3}>c_{D-2}\), and at \(A\) uses \(c_{D-2}(5)/c_{D-2}(3)=12/((D+2)(D+1))\). The rightmost ratio is increasing in \(s\). For \(s=D+1\), write \(W=(D+2)(D+3)(D+4)(D+6)\). Direct substitution gives
\[
 h(A,D+1)=\frac{7(D-2)}{2W}(D^3+17D^2+84D-72),
\]
\[
 h(B,D+1)=\frac{7}{4W}\left[D^2(D^2-21D+128)+324D+144\right].
\]
Both are positive. To check the simplification one can use \(F_D(D+1,t)=\tfrac7{7-t}(1-(t)_{D+1}/(7)_{D+1})\) for even \(D\). At \(D=4\), \(K=8\), directly
\[
 h(A,s)=\binom s3((s-3)/4-4/9),\qquad
 h(B,s)=\binom s4-\tfrac23\binom s3+\tfrac4{15}\binom s2 .
\]
They are positive at \(s=5\), and for \(s\ge6\) already \(\binom s4\ge(3/4)\binom s3\). This proves the claimed zero set, without a dimension-dependent congruence.

## 2. Bounded inverse branches and the plane

Use the signs at \(A,3\) and \(B,3\), then at \(B,3\) and \(B,4\). The normalized special polynomial is
\[
 G(x)=x(x-5)(x-3)\prod_{j=1}^m(1-x/(K+j)).
\]
The last product \(C_m(x)\) decreases on \([0,5]\), so the maximum on \([3,5]\) is at most \(5C_m(3)\), whereas at \(3/2\) it exceeds \(7C_m(3)\). In particular all special coordinates used in the proof lie in \([0,5]\). The ordinary gap and inverse branches are exactly as in DENOMINATOR.md 48–55. Weak comparisons suffice. They give a witness with ordinary coordinates in \((-1,3]\) for \(n\ge3\) since the two designated ordinary roots are at most 2 when fixed, and the moving gap ends at most at 3. In the plane the ordinary range is \([2,4]\) for \(D\ge7\), so the chart \(q_i=(x_i+1)/(n+D+8)\) already works there.

The plane also works for \(D=5,6\) by using the signs of the direction to select the moving axis. Call the maxima of \(|G|\) on \([0,3],[3,5]\) respectively \(L_G,R_G\), and those of \(|g|\) on \([2,3],[3,4]\) respectively \(L_g,R_g\). It suffices that \(L_GL_g\ge R_GR_g\). Indeed, when moving \(G\) through its right gap would ask \(g\) at its fixed root 3 to move right, the converse motion also asks \(G\) to move right, and choose the axis by the normalized maximum as usual. When it asks \(g\) to move left, the converse also asks \(G\) to move left. In that case with \(\rho=|a_g/a_G|\), either \(\rho R_G\le L_g\) or \(R_g/\rho\le L_G\), by the product inequality. A vanishing direction component just leaves the corresponding root fixed.

For \(D=5\) the function \(x(1-x/8)(1-x/9)\) decreases on \([3,5]\) by its logarithmic derivative. Thus \(R_G\le5/4\) and \(L_G\ge(63/8)(13/16)(5/6)>5\). The same ratio lower bound \(L_G/R_G>4\) survives at \(D=6\) on multiplying by the additional decreasing positive factor. At \(D=5\), \(L_g\ge|g(5/2)|=45/32\) and \(R_g\le5\). For the latter bound split \(x=3+w\) at \(w=3/4\) and use \((3+w)(2+w)(1+w)w(1-w)\). At \(D=6\) the neighboring-gap identity gives \(R_g\le2L_g\). The same chart therefore suffices for \(D=5,6\).

## 3. Reducing the total of many stationary coordinates

To obtain an *additive* bound one must also keep the sum of the ordinary inverse branches under control. In the kernel replace \(h\) by \(H\), adding each missing ordinary term \((-1)^D\binom{x_i}D\), a scalar multiple of its coordinate equation. The ordinary generating functions then agree with \((1-z)^{x_i}\) through degree D, also off the grid. For the special variable \(x\) and the ordinary sum \(S\) this gives
\[
 H(x,S)=[z^D] (1-z)^S\sum_{k=0}^D C'_k(x)z^k.
\]
Here \(C'_k=\prod_{\ell=1}^k(1-x/r_\ell)\) for \(k<D\), and \(C'_D=C'_{D-1}\) because no special difference was added. The endpoint signs on the grid are unchanged.

For \(0\le x\le5\), the first \(D-2\) coefficients through \(k=m\) are the moments of \(\operatorname{Beta}(K+1-x,x)\), with \(q=1\) if \(x=0\). Extending this moment sequence for the last three entries defines \(F_D(S,x)\) as above, now also for real \(S\). Since \(C'_k\in[0,1]\) through \(k=D-2\) and the final two entries have absolute value at most 1,
\[
 |H(x,S)-F_D(S,x)|\le |\tbinom S2|+2S+2
 \qquad(S\ge0).
\]
For \(S\ge D+1\) the preceding expansion at \(1-q\) gives \(|F_D(S,x)|\ge\binom{S-1}D\). For \(0\le S\le U\) with \(U\ge D\), there is also the bound \(|F_D(S,x)|\le\binom UD\). Indeed for every \(0\le q\le1\) the polynomial \(\sum_{r=0}^D(-1)^r\binom Sr q^{D-r}\) equals
\[
 \frac{(-1)^D}{D!}\sum_{j=0}^D \binom Dj q^{D-j}(1-q)^j
             \prod_{0\le k\le D,\ k\ne j}(S-k).
\]
This follows by expanding \(1^r=(q+1-q)^r\) and summing the truncated alternating binomial. For \(0\le S\le D\), after removing any single integer \(j\) the ordered distances to the remaining integers are at most \(1,\ldots,D\) respectively. For \(S\ge D\), the product is at most \(D!\binom SD\). The weights sum to 1. If \(U<D\), use the same estimate with U replaced by D.

Fix any nonvertical direction \((a,b)\). Choose the moving axis as in TeX 607–622 by maximizing \(|a_i|/M_i\), and let \(T=M_i/|a_i|\). Among the ordinary axes designate exactly two, those used in this edge. When the special axis moves these are fixed at 1 and 2, and when an ordinary axis moves, they are the moving one and the one fixed at \(3-k\). All others are stationary from root 0. For every \(|t|\le T\) denote by \(Y(t)\) the sum of those remaining zero-root branches \(g(y_j)=ta_j\). Each branch is convex. In fact the normalization \(p(y)=y\prod_{l=1}^{D-1}(1-y/l)\) is increasing and concave to the left of its first critical point, since \(p'\) is a positive constant times a product of positive decreasing linear factors there. Its inverse is convex, including the closed endpoint by continuity. Composition with a linear function preserves convexity. Thus \(Y(0)=0\), \(Y(t)+Y(-t)\ge0\), and \(Y(t/2)\le Y(t)/2\).

Put \(M=D+60\), \(L=\binom{M-1}D\). If \(Y(t)<M\) throughout \([-T,T]\), the usual joined path gives the desired witness, with ordinary sum at most \(M+6\). Otherwise choose a first hit \(t_0\) of \(M\) in order of increasing absolute parameter, considering both signs. Then \(Y(t)\le M\) for \(|t|\le |t_0|\). At one of \(t_1=\pm t_0/2\) we have \(0\le Y(t_1)\le M/2\).

Use two auxiliary paths on this whole symmetric interval. On the special axis follow the inverse from B, and on the two designated ordinary axes use the inverses from \((1,2)\) and \((2,2)\), respectively. These exist even in ties, by the capacity comparisons. Each path has ordinary sum \(S\in[Y,Y+6]\). Their initial values of H have strict opposite signs. At \(t_0\), for both paths,
\[
 |H|\ge L-M^2.
\]
At \(t_1\), for both paths,
\[
 |H|\le \frac8{27}L+M^2.
\]
Indeed, \(S\in[M,M+6]\) at the first time and \(0\le S\le M/2+6\) at the second. The error above is at most \(M^2\) throughout \(0\le S\le M+6\), since \(M\ge63\). For the small bound either \(M/2+6<D\) and the moment bound is 1, or \(M/2+6\le2(M-1)/3\) implies \(\binom{M/2+6}D/L\le(2/3)^D\). Moreover \(L=\binom{M-1}{59}\ge\binom{M-1}3>8M^2\). Thus the first lower bound strictly exceeds twice the second upper bound.

For both paths \(H(t_0)\) has sign \((-1)^D\) because the moment term dominates. If \(|t_0b|<L-M^2\), then \(H(t_0)-t_0b\) has this same sign on both. Otherwise \(|t_1 b|\ge(L-M^2)/2\), so \(H(t_1)-t_1 b\) has the same strict sign on both. In either case one path has a zero at nonzero parameter between zero and the time used. On this whole segment the ordinary sum is bounded above by \(M+6\), and every ordinary coordinate stays strictly above −1. A vertical direction is obtained at the origin.

Finally choose \(Q=n+D+72\), \(q_i=(x_i+1)/Q\) and the last barycentric coordinate by subtraction. On all nodes the original coordinate sum is at most \(D+K\). On every witness it is at most \(M+6+5=D+71\). All coordinates are strictly positive in this chart, and all nodes have the asserted common denominator. The kernel meets every projective direction off its zeros, proving the claim by TeX 206–221.
