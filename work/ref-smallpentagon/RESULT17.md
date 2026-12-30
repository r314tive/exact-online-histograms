# Ten points, common denominator 17

**Verified upper bound** \(8\le Q(4,2)\le 17\), using the lower bound in [LOWER-2.md](../ref-denom/LOWER-2.md). I have not proved optimality. Use the cyclic shifts of
\[
 A=(2,2,3,2,8),\qquad B=(8,3,2,3,1)
\]
divided by 17. The proof uses Brouwer's fixed point theorem and short rational interval bounds. The [standalone checker](verify17.py) needs only Python 3, with run log. It checks whole intervals, never a sample of directions.

## Coordinates and base locus

Indices are modulo 5. For a vector \(T\), let \(T*X\) denote cyclic convolution. Use
\[
 T=(171418,129021,166251,134070,399240),\qquad
 Y=\frac{T*X}{(\sum T)(\sum X)} .
\]
The circulant matrix is invertible. Every witness below has positive \(T*X\), either because \(X>0\), or because some \(X_i=1\) and all coordinates are at least \(-d=-0.105\), with \(\min T>d\sum T\). The inverse chart after dropping a common homogeneous scale is linear in \(Y\).

Take \(F_i=X_{i-1}X_{i+2}\). Correct each \(F_i\) by a linear combination of the five squares and five adjacent products to vanish at the ten preimages of the rows. The evaluation matrix on these ten monomials is invertible by exact elimination. Thus these corrected quadrics \(f_i\) form a basis. Write \(f_i=F_i+\epsilon h_i\), where \(\epsilon\) is the positive coefficient of \(X_1^2\) in \(f_0\) and all indices rotate. The checker computes these rational coefficients from the rows and \(T\), then verifies that all 25 products \(X_j f_i\) are independent modulo 1009. They fill the cubic vanishing kernel since degree-two interpolation surjects and we may multiply by a linear form nonzero at every node. Hence there are no other projective zeros. Indeed at an extra zero some cardinal quadric would be nonzero (these ten and the five corrected quadrics constitute a basis), and its product with a linear form vanishing at its own node but nonzero at that zero is a contradiction.

## Direction argument

Fix \(a\in[-1,1]^5\) with \(a_j=1\), possible up to scaling and sign. Suppose no nonzero multiple is met. Call an edge \(i\) available if \(a_i\ge0.51\). The following construction joins the ends of each available edge and joins consecutive available edges at their common vertex. It uses a continuous family of self-maps of the five-cube, with parameter-dependent scalar \(\tau>0\). At every fixed point the residuals \(f_i(X)/\epsilon-\tau a_i\) have the same weak sign. Their sum \(S\) is nonzero under the supposition. Thus the ends along any joined chain have a common attainable sign. Indeed, otherwise two ends would have disjoint sets of attainable signs (nonempty subsets of a two-element set), one strictly positive and one strictly negative. Along the concatenated path \(M_s\), \(0\le s\le1\), apply Brouwer to
\[
 (X,s)\longmapsto (M_s(X),\operatorname{clip}_{[0,1]}(s+S(X,s))).
\]
Neither endpoint permits a fixed point, and an interior one forces \(S=0\). This step avoids any uniqueness requirement.

### The maps

In local coordinates centered at vertex 0 write \(X=(1,y,w,z,x)\). Then \(F=(xw,z,xy,w,yz)\). Put
\[
 G_0=h_0-xh_3,\quad G_4=h_4-yh_1,\qquad
 \tau_0=G_0/(a_0-xa_3),\quad \tau_4=G_4/(a_4-ya_1).
\]
Only use a quotient when the relevant edge is available and the denominator positive. Set \(D_i=\epsilon(\tau a_i-h_i)\). Each map first clips its inputs coordinatewise to the stated box, including prescribed coordinates. Outputs are in that box. Thus inputs at a fixed point are unchanged by clipping.

1. For the outgoing half of edge 0 take \(\tau=\tau_0\), \(0\le t\le1\), with \(x,w,z\in[-d,d]\), \(t\le y\le t+(1-t)d\). The output is
\[
 y'=t+(1-t)\operatorname{clip}_{[0,d]}(D_2/d),\quad
 x'=D_2/y',\quad w'=D_3,\quad z'=D_1.
\]
Here \(y'>0\), and at \(t=0\) we have \(x'=d\). Only residual 4 can survive since \(h_0+xD_3/\epsilon=\tau a_0\).
2. For the incoming half of edge 4, use \(\tau=\tau_4\), prescribe \(x\) decreasing from 1 to \(d\), and take \(y,w,z\in[-d,d]\). Output
\[
 y'=D_2/x,\quad w'=D_0/x,\quad z'=D_1 .
\]
Only residual 3 can survive. Rotate this rule one position to finish edge 0.
3. At the midpoint of edge 0, \(X_0=X_1=1\), the two formulas for the outputs coincide for the same \(\tau\). Interpolate linearly between the two choices of \(\tau\). With positive denominators, both choices yield the same sign for their difference from \(\tau\) at a fixed point, because multiplying each difference by its denominator gives the same residual 0, using \(x=D_2,w=D_3\). Hence this residual is zero. Only residual 4 can survive.
4. To pass an intervening vertex where edges 4 and 0 are both available, keep \(x=d\) in the incoming rule and interpolate \(\tau\) from \(\tau_4\) to \(\tau_0\). The outputs depend affinely on \(\tau\). Residuals 3 and 4 equal
\[
 \frac{a_0-da_3}{d}(\tau-\tau_0),\qquad
 (a_4-ya_1)(\tau_4-\tau),
\]
respectively. They have the same weak sign. At \(\tau_0\), \(D_0/d=D_3\) identically and \(0<D_2/d\le d\). To match the outgoing box continuously, first raise the lower clipping limit of \(y\) from \(-d\) to zero. Then, in the outgoing rule at \(t=0\), lower the lower clipping limit of \(x\) from \(d\) to \(-d\). During this change \(x'=d\).

The routine `path` verifies every box assertion by outward integer intervals. For the outgoing ratio, if \(0<D_2\le d^2\) then \(0<x'\le d\). For \(D_2\le0\) bound \(D_2/t\) and for \(D_2>d^2\) bound \(D_2/(t+(1-t)d)\). The entire first parameter interval has \(0<D_2\le d^2\). The incoming check at \(x=d\) and the separate \(\tau_0\) check give the vertex bounds by convexity. The same applies to the two midpoint maps under cyclic relabeling.

### Propagating the sign

Take the maximal connected chain of available edges containing the maximal edge. At the outgoing start of the maximal edge relabel \(j=0\). Every fixed point has \(x=d\), \(y>0\), \(R=G_0/G_4>0\). Negative residual 4 would require
\[
 a_4>y a_1+(a_0-da_3)/R\ge-y+(1-d)/R>0.9928.
\]
Here and below use the rational enclosures in `endpoints`. If negative is a common sign then edge 4 is also available. At its outgoing start the analogous bound is
\(a_3>y+(0.9928-d)/R>1.15\), using the new endpoint's \(y,R\), which contradicts normalization. Therefore each successive available edge admits a positive fixed point at its incoming end. Relabeling that end as vertex 0, we obtain from residual 3
\[
 a_0>d a_3+R(a_4-ya_1).
\]
For clarity undo the local rotation and let \(a_0=1\) globally. Given lower and upper bounds \(L,U\) on \(a\), use
\[
 L_{i+1}\leftarrow\max\left(L_{i+1},\min_{(y,R)}
   [d L_{i-1}+R(L_i-y U_{i+2})]\right)
\]
for each successive available edge. The minimum uses interval lower bounds over the endpoint chart. The checker narrows the fixed-point box five times by its defining equations, partitions the remaining \(y\)-interval into 256 subintervals and discards a subinterval only when it is disjoint from the enclosure of its own fixed-point output.

Suppose \(a_3\le0.51\). If \(a_4\le0\) the first three forward bounds are \(0.6407,0.5917,0.5222\). If \(a_4\ge0\) they are \(0.7457,0.6724,0.5554\). Both contradict the supposition. Thus \(a_3>0.51\). Up to four passes through edges 0 to 3 now give bounds \(0.7943,0.6821,0.5684,0.4633\). In particular all these steps use available edges. With the additional upper bound \(a_3\le0.58\) the same recurrence forces \(a_3>0.586\), and with \(a_4\le0.49\) it forces \(a_4>0.492\). Hence all five entries are at least 0.49 and at least four are at least 0.58.

### All coordinates positive

Put \(P=\min_i a_{i-1}a_i\), \(p_i=P/(a_{i-1}a_i)\). Then \(b_i=F_i(p)=P^2 a_i/\prod a_k\ge 0.49^2\cdot0.58\), by canceling one minimizing pair. For \(0\le X_i\le\sqrt2\) put \(r_i=1-\epsilon h_i(X)/b_i\). The positive and negative coefficient sums give \(1-u\le r_i\le1+v\), with \(u<0.201,v<0.070\). The map
\[
 X_i' = p_i\frac{\sqrt{\prod r_k}}{r_{i-1}r_i}
\]
is positive and has squared components at most \((1+v)^3/(1-u)^2<2\). At a Brouwer fixed point \(f(X)=b\), a contradiction. This proves coverage of every real projective direction in the interior of the simplex. By the direction criterion of Section 2, four real quadrics cannot suffice.

## Verification

Run `nice -n 15 python3 -IBS verify17.py` from this directory. The run used native Darwin 25.6.0 arm64, Python 3.14.4, one process, standard library only. Integer arithmetic and rational elimination establish the certificate. Floating point is only for log formatting. No literature search, publication or external systems were used.
