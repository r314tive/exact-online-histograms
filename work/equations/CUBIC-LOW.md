# The counting endpoint for ten or fewer dimensions in degree three

**Claim.** For \(4\le n\le10\), the common denominator for \(N=\binom{n+3}3-n-1\) interior nodes requiring \(n+1\) cubics equals \(n+4\).

Use all integral nonnegative tuples of sum 3 and length \(n+1\), except the pure vertices. Put \(g(x)=x(x-1)(x-2)\). By cardinal interpolation their kernel in degree three has basis \(g(x_i)\), with \(x_i=(n+4)q_i-1\) in all barycentric coordinates. It remains to realize every projective line on \(\sum x_i=3,\ x_i\ge-1\). Suppose a line is missed. Normalize the prescribed vector to \((1,a_1,\ldots,a_n)\), with \(b=\max_i|a_i|\le1\). If \(b=0\) the omitted pure vertex works, so assume \(b>0\). In the following parameterizations the first coordinate x satisfies \(g(x)=t\), and the other coordinates have values \(g(y_i)=t a_i\). A zero of the sum defect \(x+\sum y_i-3\) at any nonzero parameter gives a solution.

## Sign rules

Set \(H=2/(3\sqrt3)\), \(T=H/b\), \(A=1+\sum a_i\). All passive coordinates have three continuous inverse branches on \([-T,T]\), starting at 0,1,2. Call these L,M,U. They all stay above \(-1\). The first coordinate can vary throughout \([0,2]\) with \(|g(x)|\le H\), keeping the passive branches prescribed. At its roots the sums are the sum K of the starting passive indices plus 0,1,2 respectively. On the external branches use \(x\ge2,\ 0<t\le T\) or \(-1\le x<0,\ -\min(T,6)\le t<0\).

On the positive external branch, assignments with \(K=0\) have strictly negative defect and those with \(K\ge2\) strictly positive defect. For \(K=1\) the defect starts at zero at \(x=2\), and must be negative on the preceding interval \(1<x<2\). Thus the derivative at 2 in t is nonnegative, and if the defect is negative at any positive external parameter this derivative is zero.

On the negative external branch \(K\le2\) gives negative defect and \(K\ge4\) gives positive defect. For \(K=3\) the defect starts at zero at \(x=0\) and must be positive for \(0<x<1\). Thus the derivative in t at zero is nonnegative, and if the defect is positive at any negative external parameter this derivative is zero. In either derivative test the derivative is
\[
             \frac12\left(A-3\sum_{i\text{ starting at }1}a_i\right).
\]
All these implications allow ties because no zero is permitted at the switch itself.

## A switch before the lower face

Suppose \(T\le6\), and choose k with \(|a_k|=b\). If \(a_k=b\), then at \(t=T\) the L and M branches at k meet. Hence the assignment with just k at index 1 has negative defect, forcing \(A=3b\). At \(t=-T\), the M and U branches at k meet. For any two distinct other indices \(i,j\), the assignment putting \(k,i,j\) at 1 has positive defect by comparison with the assignment switching k to 2. Thus \(A=3(b+a_i+a_j)\) for every such pair. As there are at least three other indices this forces all other \(a_i=0\) and \(b=1/2\). But at \(t=-6\), the first coordinate is \(-1\), the kth L coordinate is strictly negative, and two of the zero-direction coordinates may start at 2. That assignment starts with positive defect at \(t=0,\ x=0\) and ends with negative defect, a contradiction.

If \(a_k=-b\), then at \(t=-T\) the L and M branches at k meet. Every index assignment of sum 3 excluding k has positive defect by switching k from 0 to 1. Thus \(A=3a_i\) for each other i (use indices 1 and 2 at distinct other positions), and \(A=3(a_i+a_j+a_l)\) for three others. It follows that \(A=0,\ b=1\), and all other coefficients vanish. But the first and kth coordinates can be \(u,2-u\) for \(0<u<1\) and another coordinate can be 1. Again the line is realized.

## No switch before the lower face

Now \(b<H/6\). At \(t=-6\) write the passive roots as
\[
 L_i=v_i+w_i,\quad M_i=1-2w_i,\quad U_i=2-v_i+w_i,\qquad
 |w_i|<1/(2\sqrt3),\quad v_i=1-\sqrt{1-3w_i^2}.
\]
This follows from the quadratic formula. At \(t=6\) the signs of the w's reverse. Write \(V=\sum v_i,\ W=\sum w_i,\ Y=V+W\). The all-L test at \(t=6,\ x=3\) gives \(W>V\). In particular \(Y>0\).

At \(t=-6,\ x=-1\), switching any four passive indices to M gives positive defect. Thus for \(h_i=3w_i+v_i\) we have
\[
                      \sum_{i\in I} h_i<Y\qquad (|I|=4).
\]
Averaging gives \(4(3W+V)<n(W+V)\), impossible for \(4\le n\le8\) since \(W>V\ge0\).

Suppose \(9\le n\le10\). All singleton derivative tests above are strictly positive since \(1-(n+3)b>0\). At \(t=-6\) the assignment with M at i and U at j, \(i\ne j\), must therefore have negative defect. Hence \(Y<1+h_i+2v_j\). As some \(h_i<Y/4\) and \(v_j<1/7\), it follows that \(Y<12/7\).

The map \(\phi(h)=w+v\) with \(h=3w+v\) is increasing and convex, since \(v'=3w/\sqrt{1-3w^2}\) increases from \(-1\) to 1 and \(\phi'=(1+v')/(3+v')\). Continue by the tangent of slope \(1/2\) above \(h=1\). We have \(\phi(0)=0\), \(\phi(h)\le h/2\) for \(h\ge0\), and \(\phi(h)\le h/5\) for allowed negative h, by \(v/|w|\le 2\sqrt3-3<1/2\). For \(0<h\le3/7\), \(\phi(h)<2h/5\), since \(0<w\le 1/7\) and \(v/w=3w/(1+\sqrt{1-3w^2})<1/3\).

Order the h's decreasingly and put \(c=h_4<Y/4\). By monotonicity and convexity, retaining the lower bound c on the first four, putting all their excess over c into a single entry, and raising all later entries to c, gives
\[
                 Y\le\phi(Y-3c)+(n-1)\phi(c).
\]
For \(c<0\) the right side is at most \(Y/2+((n-1)/5-3/2)c<Y\). On \(0\le c\le Y/4\) it is a convex function whose endpoint values are at most \(Y/2\) and \(n\phi(Y/4)<Y\), since \(Y/4<3/7\). Again a contradiction. This proves the claim on the closed simplex.
