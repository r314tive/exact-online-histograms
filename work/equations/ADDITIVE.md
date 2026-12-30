# Additive denominators. Large degrees

**Claim.** For every sufficiently large \(D\), **uniformly** for every \(n\ge2\), the simplex obstruction on \(N=\binom{n+D}n-n-1\) independent rational points can be realized with common denominator
\[
  Q=n+D+15 .
\]
This is an existence assertion with an absolute threshold in D. No choice of a numerical threshold is implicit. Pair it with a fixed-degree argument for an absolute additive bound. Uniform big-O constants throughout this note do not depend on n.

## Nodes

Use the single special axis of DENOMINATOR.md, this time with
\[
 m=D-3,\quad c=14,\quad
 r_0=0,\qquad r_j=c+j\ (1\le j\le m),\qquad
 r_{D-2}=A=7,\quad r_{D-1}=B=4.
\]
Use the ordinary axes \(0,1,\ldots,D-1\), in order. All roots in this note are integers. Retain all the product nodes whose **indices** sum to a number in \([1,D]\). Then the sum of their physical coordinates is at most \(D+c\) for large D. Send them into the open simplex by \(q_i=(x_i+1)/Q\), with the last barycentric coordinate determined by subtraction.

Use the n coordinate polynomials from the manuscript. Write \(x=x_1\) and \(S=\sum_{i=2}^n x_i\). With the coefficient convention \([z^j] (1-z)^S=(-1)^j\binom Sj\) for real S use the extra equation
\[
 H(x,S)=[z^D] (1-z)^{S-1}
            \sum_{j=0}^{D-1} d_j(x)z^j,\quad
 C_j(x)=\prod_{\ell=1}^j(1-x/r_\ell),\quad d_j=C_j-C_{j-1},
\]
where \(C_{-1}=0\). Its total degree is at most D. It agrees at all product nodes with the Newton equation from the paper. It equals one at the origin and vanishes on all retained nodes. At ordinary total \(s>D\) and \(x=0\) the value is nonzero. At \(x=r_j,\ 1\le j\le m\), the coefficients \(C_i(r_j)\), \(0\le i<j\), alternate strictly because the initial roots increase. Thus the product-node value never vanishes for \(j+s>D\).

## The two remaining columns

Use rising factorials. Define
\[
 P_k(x)=\frac{(c+1-x)_k}{(c+1)_k},\quad
 R_j(x)=\frac{(x)_j}{(c+1)_j},\quad
 F(x,S)=\sum_{k=0}^D (-1)^{D-k}\binom S{D-k}P_k(x).
\]
Here \(P_k=C_k\) for \(0\le k\le m\). For \(0<x<c+1\), \(P_k\) is the kth moment of a beta variable \(u\) with parameters \(c+1-x,x\), and \(R_j\) is the jth moment of \(1-u\). In particular
\[
 F(x,S)=[z^D] (1-z)^S\,\mathbb E[(1-uz)^{-1}]
       =(-1)^D\sum_{j=0}^D R_j(x)\binom{S-1-j}{D-j}.             \tag{1}
\]
Indeed expand the reciprocal at \(u=1\) by using
\((1-uz)^{-1}=(1-z)^{-1}\sum_{j\ge0}(-z(1-u)/(1-z))^j\).
There are only finitely many relevant coefficients. The exact difference is
\[
 H-F=-P_D+SP_{D-1}-\binom S2 P_{D-2}
       +\binom S2 C_{D-2}-(S-1) C_{D-1}.                       \tag{2}
\]
This follows by multiplying the partial sum of differences by \((1-z)^{S-1}\) and keeping the last endpoint. In particular \(C_{D-1}=0\) at both \(x=A,B\), while \(C_{D-2}/P_m=1-x/A\).

For integer \(s\in[0,D]\) direct integration gives
\[
 |F(x,s)|/P_D(x)=(x)_s/(D+c-x)^{\underline{s}},
 \qquad\operatorname{sign} F(x,s)=(-1)^s ,
\]
where the denominator is falling. For \(x=A,B\) the consecutive ratio \((x+s)/(D+c-x-s)\) is increasing. Therefore the maximum on \(3\le s\le D\) occurs at an endpoint. Its value tends to zero as \(D\to\infty\), since the ratio at 3 is \(O(D^{-3})\) and the one at D is \(O(D^{2x-c-1})\). Also \(P_{D-i}(x)/P_m(x)=1+O(D^{-1})\) for \(0\le i\le2\). Hence for either column
\[
 H(x,s)/P_m(x)=-1+s-(x/A)\binom s2+o(1)\,s^2
       \qquad(3\le s\le D)
\]
uniformly. The leading expression at \(A\) is negative for every \(s\ge3\), and at \(B\) negative for \(s\ge4\), in both ranges bounded above by a negative absolute constant times \(s^2\). The exact remaining values at B for \(s=2,3\) are \(3P_m/7,2P_m/7\) respectively. In particular neither column has any unintended zero in this range.

For integer \(s>D\), all the summands in (1) have the same sign. The first alone gives \(|F|\ge\binom{s-1}D\). By (2) we have \(|H-F|\le C s^2D^{-x}\) for \(x=A,B\). The ratio \(s^2/\binom{s-1}D\) decreases on the integers \(s>D\) for \(D\ge3\), so the error is smaller than the first summand for all sufficiently large D. This even excludes all other product nodes outside the simplex. The n coordinate polynomials also exclude infinity, with simple intersections on their full product grid. Rank follows from triangularity, as before.

## A uniform estimate near ordinary total D

For \(15/4\le x\le7,\ -1/2\le\theta\le 9/2\), (1) with \(S=D-\theta\) reads
\[
 F(x,D-\theta)=(-1)^D\sum_{j=0}^D R_j(x) b_{D-j}(\theta),
 \qquad b_k(\theta)=(-1)^k\binom{\theta}k .
\]
Uniformly \(R_j(x)=O((1+j)^{-8})\), \(P_m(x)=O(D^{-x})\), and \(|b_k(\theta)|=O((1+k)^{-\theta-1})\). These follow by products (or uniform gamma ratios). For the last bound start at \(k=6\) and use \(b_{k+1}=b_k(1-(1+\theta)/(k+1))\), including the case of a zero. Splitting at \(j=D/2\), the part above the split is \(O(D^{-7})\). The rest is \(O(D^{-\theta-1})\). At the two fixed \(\theta=\pm1/2\), its quotient by \(b_D(\theta)\) converges uniformly in x to \(\sum_{j\ge0}R_j(x)\ge1\). This follows by the same uniform bounds, fixed-j convergence of the quotient of the b's to 1, and \(|b_D(\theta)|\asymp D^{-\theta-1}\) at these two values.

Set
\[
 \theta_*=-1/2 \text{ for even D},\quad
 \theta_*=1/2 \text{ for odd D},\qquad T=D-\theta_*.
\]
At either choice \((-1)^D b_D(\theta_*)>0\). Equation (2) costs \(O(D^{2-x})=O(D^{-7/4})\) uniformly. Consequently
\[
 H(x,T)\ge c_0 D^{-1-\theta_*}, \qquad
 |H(x,T-h)|=o(D^{-1-\theta_*})\quad(1/2\le h\le4),              \tag{3}
\]
for some absolute \(c_0>0\), uniformly over x. The parity choice is made before the direction is chosen.

## Directions and the cutoff

Use the special coordinate polynomial
\[
 G(x)=x(x-7)(x-4)P_m(x).
\]
Its moving gap is \([4,7]\). Its maximum modulus there is \(O(D^{-4})\), while \(|G(15/4)|\asymp D^{-15/4}\). Thus the fixed branch out of 4 for either sign of the target stays in \([15/4,7]\) whenever the target is bounded by the moving maximum. For each ordinary coordinate take the moving gap \([2,3]\), or \([3,4]\) if \(n=2\). The capacity comparisons in DENOMINATOR.md still apply. In addition for large D the lower branch out of 0 stays between \(-1\) and \(1/2\). Indeed, for \(g(v)=\prod_{j=0}^{D-1}(v-j)\), \(|g(1/2)|\asymp \Gamma(D-1/2)\) while the moving maximum is at most \(6(D-3)!\) for the first choice, \(24(D-4)!\) for the second.

For a nonvertical direction \((a,b)\), choose a moving coordinate i maximizing \(|a_i|/M_i\), with \(M_i\) its moving maximum. Use \(g_i(x_i)=ta_i\) on the moving gap. From either endpoint the oriented t interval goes from 0 to the same value \(t_*\) of modulus \(M_i/|a_i|\). Take fixed inverse branches on the other axes starting at the same chosen roots on both paths. For special motion use ordinary total 3 from 1 and 2, or a single 3 when \(n=2\). For ordinary motion use the special root 4 and one other ordinary 1, or only 4 when \(n=2\). The two initial values of H have opposite signs by the column formulas. Without a domain restriction the two paths join at \(t_*\), so \(H-tb\) has a zero at nonzero t.

Write \(W(t)\) for the sum of the ordinary branches all starting at 0, including the moving axis when ordinary. For \(n\le3\) the coordinate-sum bound is automatic. For \(n\ge4\), introduce two additional paths with this same vector a and t interval. Both have special root 4. In the first, start ordinary branches at 1 and 2 and leave all the others low. In the second make one further switch from 0 to 2 on a third ordinary axis. Denote the two sums by \(S_+,S_-\), in order of their initial signs for H. The second sign is negative since its initial sum is 5. We have
\[
 W\le S_+,\qquad 1/2\le S_- -S_+\le4 .
\]
Indeed branches out of 1 lie in \([0,2]\), those out of 2 in \([1,3]\). Branches from ordered roots remain ordered by the strict monotonicity on either side of the critical value in each gap, with ties permitted.

If \(S_-\) reaches T, stop at the first such time. By (3), \(H(x,S_-)>H(x,S_+)\) there. The common term \(tb\) cancels. Initially the inequality was reversed with strict opposite signs for \(H-tb\), so a nonzero parameter gives a zero on one of the two additional paths. On the truncated paths the sum of all coordinates is at most \(T+7\). If the threshold is never reached, use the primary joined paths. Throughout, \(W<T\), and at most two ordinary coordinates switch from a low branch. Their total increase is at most \(3+4=7\). The special coordinate is at most 7, so the total is at most \(T+14<D+15\). Every coordinate is strictly above \(-1\). The origin covers the vertical direction and respects the same chart. Thus every projective direction is realized in the open simplex, giving the desired lower bound against all real equations. These paths make no strict transversality assertion.
