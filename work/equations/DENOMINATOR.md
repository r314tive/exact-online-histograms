# An optimal order for the common denominator

For every sharp pair \(n,D\) in the simplex theorem, put \(N=\binom{n+D}{n}-n-1\). Among configurations of \(N\) distinct interior points of the standard simplex needing \(n+1\) equations, the least common barycentric denominator has order \(\Theta(n+D)\), uniformly in \(n,D\). This is an assertion about coordinates of examples. It does not minimize the number of points or the height of the equations.

## Counting

Positive barycentric coordinates with common denominator \(Q\) give just \(\binom{Q-1}{n}\) points. For \(Q\le n+D\) this is less than \(N\) since
\(\binom{n+D-1}{n-1}>n+1\)
throughout the sharp range. Thus \(Q\ge n+D+1\).

## The integer grid for \(n\ge3,D\ge3\) and \(n=2,D\ge7\)

Only one axis is special. Let \(m=D-3\) and set
\[
 r_0=0,\qquad r_j=-25(m+j) \ (1\le j\le m),\qquad
 r_{D-2}=A=5,\quad r_{D-1}=B=3 .
\]
On every other axis use \(0,1,\ldots,D-1\), in order. Retain the indices with sum between 1 and D as in the manuscript. Use the same Newton interpolation formula for \(h\) (equation labelled interp), now without the prime congruence. Independence and the count \(N\) still follow by triangularity.

Write \(s\) for the sum of the ordinary indices. On those axes the generating functions of the differences are exactly \((1-z)^j\). For special index \(j>0\) the value at the grid node is
\[
 h=[z^D] (1-z)^s R_j,\qquad R_j=\sum_{k=0}^{j-1} C_k(r_j)z^k,\quad
 C_k(t)=\prod_{\ell=1}^k(1-t/r_\ell).
\]
For \(j=0\) it is the ordinary truncated binomial sum. This is 1 at the origin and nonzero of sign \((-1)^D\) if \(s>D\). For \(1\le j\le m\) the coefficients of \(R_j\) alternate strictly, so there is no cancellation when \(s+j>D\). The selected nodes have value zero by telescoping in every case.

At \(A\) and \(B\) put \(a=C_m(5)>0,b=C_m(3)>0\). Then \(R_A\) has last term \(az^m\) and \(R_B\) ends in \(bz^m+(2b/5)z^{m+1}\), using the root to denote the index. We exclude accidental extra zeros by ordinary divisibility of rational numbers at 5. For \(t=A,B\) and \(0\le k\le m\),
\[
 \frac{C_{m-k}(t)}{C_m(t)}
 =\prod_{\ell=m-k+1}^m\frac{r_\ell}{r_\ell-t}
\]
has 5-adic valuation at least \(k\) for \(A\) and \(2k\) for \(B\). For \(s\ge3\), divide \(h(A,s)\) by \(a\binom{s}{3}\). The last summand becomes \(-1\). Each earlier nonzero summand has valuation at least \(k-v_5((3+k)!)>0\) for \(k\ge1\). Indeed \(\binom{s}{3+k}/\binom{s}{3}\) has numerator a product of integers over a divisor of \((3+k)!\), and \(v_5(l!)\le(l-1)/4\). For \(s\ge2\), divide \(h(B,s)\) by \(b\binom{s}{2}\). The last summand now becomes \(2/5\). All others have nonnegative valuation by the same estimate, including \(k=0\). This proves nonvanishing for all \(s\), without any dependence on \(n\). The coordinate equations again rule out all other complex projective points, and the zeros are simple.

## Two sign changes

On the special axis use the gap \([3,5]\), fixing ordinary indices of sum 3. At \(A,B\) the values are \(-a\) and \(b/5\). To move along an ordinary axis fix the special root at \(B\) and move the ordinary total from 3 to 4. We have
\[
 h(B,4)=C_{m-1}(3)-8b/5<0,
\]
where \(C_{-1}=0\). Thus this edge too has both signs.

For the special coordinate polynomial normalize by dividing out the constant \(\prod |r_j|\) of its negative-root factors, obtaining
\[
 G(x)=x(x-5)(x-3)\prod_{j=1}^m(1-x/r_j).
\]
On the moving gap, \(|G|\le5/(1-1/5)=25/4\) since \(\sum |r_j|^{-1}<1/25\). At \(3/2\) it exceeds 7. The two gaps incident to the fixed root 3 therefore have capacities at least the moving maximum. No coordinate outside \([0,5]\) is needed on this axis for direction coverage.

For \(n\ge3\) choose a common ordinary gap \([k,k+1]\) of smallest maximum among the gaps incident to 1 or 2. Take \(k=1\) for \(D=3,4\) and \(k=2\) for \(D\ge5\). The comparison follows by reflection and the identity
\[
 |g(t+1)/g(t)|=(t+1)/(D-1-t),\qquad
 g(t)=\prod_{i=0}^{D-1}(t-i),
\]
for \(0<t<D-1\) away from the roots. In particular \([0,1]\) has at least that maximum. For the special edge use ordinary indices 1 and 2, all others zero. For an ordinary edge use an additional fixed ordinary index \(3-k\), all others zero. All gaps at the required fixed roots have the necessary weak inequality. When \(n=2,D\ge7\) take the ordinary gap \([3,4]\) and fix ordinary index 3 during the special motion. The other incident gap \([2,3]\) has at least the chosen maximum by the same identity for \(D\ge8\), and reflection for \(D=7\).

The line-covering proof of the manuscript now applies with weak inequalities. The selected inverse branches are still continuous at the critical endpoints. No assertion of stability uses those equalities. There is a nonzero vertical value at the origin. Every ordinary coordinate used in a witness is between \(-1\) and 4. The only possible negative extension is from 0, and \(|g(-1)|=D!\) exceeds the chosen maximum. For \(D=3\) the fixed root 2 can also use its outer ray, with \(|g(3)|=6\). The same exterior comparison at any root 0 follows by bounding the product in a unit interval \([i,i+1]\) by \((i+1)!(D-1-i)!\).

## The affine chart

Use
\[
 Q=50m+6n+D+10,\qquad
 q_1=(x_1+50m+1)/Q,\quad q_i=(x_i+2)/Q\ (i\ge2),\quad
 q_{n+1}=1-\sum q_i .
\]
The lower bounds are positive on the nodes and witnesses. On the nodes the ordinary coordinate sum is at most \(D\). On the witnesses it is at most \(4(n-1)\). These inequalities give strict positivity for the final coordinate as well. This chart suffices for the obstruction even when the box containing the whole grid is larger. Any extra simultaneous zero would have to be a grid point already excluded.

The cases \(n=2,D=4,5,6\) and \(n=4,D=2\) use the fixed rational examples from the paper. For \(D=2,n\ge5\), the Boolean construction has \(Q=4n+1\) using \(q_i=(x_i+2)/Q\), since all witnesses lie in \([-1,2]^n\). This completes the upper bound. Only denominators of the point coordinates are controlled.
