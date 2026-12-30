# Independent audit of the planar denominator

**Conclusion.** I find no counterexample or substantive gap. For exactly
\(N=\binom{D+2}2-3\) distinct interior points of the closed standard triangle,
with one integer denominator for all barycentric coordinates, the claimed answer is
\[
Q_{\min}=\begin{cases}
D+4&D=4,5,6,8,\\
D+3&D=7\ \text{or}\ D\ge9.
\end{cases}
\]
Here exactly three real equations of total degree at most \(D\) must be necessary
and sufficient. A minimum for this problem does not exist in positive degree below four.
The cutoff for the even degrees is 10.

I checked the final REVIEW.md and SMALL.md from ../ref-plane-den and the three final
scripts at the hashes in replay.log. I reran all three and compared each output
byte for byte. I also wrote independent exact checks of the finite parts. The
shorter lower proof below is my main suggested simplification. No root-counting
routine is needed.

## What is being tested

When the vanishing kernel has dimension three, choose a basis \(F\).
If its common zero set on the triangle is the prescribed set, two equations
suffice precisely when some projective direction is missed by \(F\) away
from its base points. Indeed two independent rows have a common kernel line
in value space, and one row can be augmented. Conversely a projectively
surjective evaluation gives an additional zero of every pair. A base point
outside the prescribed set rules out admissibility immediately.

At most \(\binom{D+1}2<N\) interior points fit a common denominator
\(Q\le D+2\) for \(D\ge4\). At \(Q=D+3\) write
\(x_i=Qq_i-1\), so \(\sum x_i=D\) and \(x_i\ge-1\).
The full integer triangle of nonnegative coordinates is unisolvent by
the cardinal products \(F_A=\prod_i\binom{x_i}{A_i}\), \(|A|=D\).
Every triple of omissions therefore gives the entire three-dimensional
kernel, even if its common zeros fail the base-point test. At \(Q=D+4\)
the rank checks in small.py use all degree-bounded monomials. They establish
the whole kernel once the three displayed forms are independent.
A smaller common denominator for any example would contradict the lower
proof, irrespective of individual coordinate reductions.

## Shorter lower proof for all four exceptions

**simple_lower.py** enumerates every unordered triple, with no symmetry
reduction before the final two identifications. It uses no source logs or
witness tables. If the omitted indices share a positive coordinate, their
cardinals vanish on a whole line through the triangle. For the other triples
test a projective line \((1,p/q,0)\) in each of the three cyclic orders
\((A,B,C)\), with \(1\le q\le8\), \(0<|p|\le8\).
No assumption about sufficiency of this list is needed. It gives actual
obstructions in every case in the column headed Missed line with zero component.

| D | All triples | Common line | Missed line with zero component | Left |
|---|---:|---:|---:|---:|
|4|455|301|154|0|
|5|1330|1025|305|0|
|6|3276|2745|531|0|
|8|14190|12922|1260|8|

A zero of \(F_C\) fixes some \(x_j=t\) with
\(\max(A_j,B_j)\le t<C_j\), since otherwise another required component
vanishes. Split the whole closed segment into successive unit segments
\([u,v]\) with integral endpoints, including all boundary endpoints where
one coordinate is \(-1\). On each one form
\[
 D!(1+s)^D(q F_B-p F_A)((u+sv)/(1+s)).
\]
Its coefficients are calculated by multiplying the linear factors
\((u_i-r)+(v_i-r)s\), with the multinomial scale. If they have a common
weak sign and some coefficient is nonzero, the expression is nonzero for
all \(0<s<\infty\). Check both endpoints separately, allowing equality
only where \(F_A=0\). This even handles tangencies at excluded nodes.
No Sturm sequence, approximate roots or subdivision beyond unit segments
is needed. The separate lower.py check, using the original three preliminary
filters but testing every triple, also recovers the orbit counts
13, 23, 31, 46 and the same final exceptions.

**The last eight triples** form the stated orbits of size six and two.
Exchange \(x,y\) in the second representative and allow independent nonzero
rescalings of the cardinal basis. Write \(P(t)=\prod_{i=0}^6(t-i)\),
\(z=8-x-y\), \(F=(P(x)y,P(y)z,P(z)L)\) and use
\((L,a,b,c)=(z-7,10,-1,-3)\) or \((x,12,-1,14)\).
For \(f=aF_2-bF_1\), \(g=aF_3-cF_1\), bezout.py forms the eight-by-eight
coefficient matrix in \(u,v\) of
\[
 \frac{f(x,u)g(x,v)-f(x,v)g(x,u)}{u-v}
\]
by direct integer polynomial arithmetic. If \(u\) is a common root the
matrix has a null vector \((1,u,\ldots,u^7)\) on one side. This necessity
requires no leading-coefficient or squarefreeness assumption. Its determinant
is computed by a subset expansion, with no interpolation. Both determinants
have degree 64. Their multiplicities at \(x=0,\ldots,8\) are respectively
\((7,10,7,6,5,4,3,1,1)\) and \((8,7,8,7,5,4,3,1,1)\). After division,
the two residual degree-20 polynomials have a strict sign on the closed
interval \([-1,10]\) by the same coefficient test on half-unit intervals
(the first needs only unit intervals). Exact coefficient lists are in
bezout.log. A common curve cannot occur, since the determinant is nonzero
and \(f\) has constant leading coefficient \(-a\) in \(y\), excluding a
vertical component.

There is also a short way to finish the exceptional fibers. At \(x=0,\ldots,6\)
or \(y=0\), \(F_1=0\). At \(x=7\), for \(-1\le y\le2\),
\[
 f/y=P(7)+a(1-y)\prod_{i=1}^6(y-i)>0.
\]
The product with \(1-y\) is nonnegative on both sides of 1 in this interval.
At \(x=8\), \(-1\le y\le1\), \(f/y=P(8)-aP(y)>0\), since
\(P(8)=40320\), \(a\le12\) and \(P(y)\le720\). This avoids a specialized gcd test.

## Upper checks in degrees 4, 5, 6, 8

**Quartic.** On the three lines the restricted quadratics have exactly the stated two
simple roots, disjoint from the other line intersections. Off the lines the
coefficient matrix is invertible, giving exactly the three stated points.
These arguments work over the complex affine plane too. Pairwise shared
line factors are intentional. The triple has no common component. The
same leading restrictions on the lines at infinity, and the independent
quadratic monomials away from them, exclude projective base points there.
The evaluation rank is 12. The disk centered at \((19/8,11/8)\) of radius
\(1/2\) stays in the chart. The derivative normalization has determinant
\(-800415/4194304\). Direct symbolic expansion in the radial and angular
parameters in small.py, using Cramer's rule, reproduced all four strictly
positive minima in SMALL.md without interpolation. In particular positivity
holds at arc junctions and at the circle. The outward field has a zero
because a fixed point of the projected map on the boundary would have an
inward or tangent field there. A zero with \(h\le0\) would force the center,
where \(h=1\). The disk has no common zero, so compactness legitimately covers
the projective directions at infinity.

**Quintic.** Direct expansion gives degree exactly five, 18 retained nodes
and full evaluation rank. The two univariate forms force the grid, and
the third form is nonzero at every deleted point. The vertical direction
is available at \((0,1)\). For a retained endpoint \((l,k)\) on
\(p(x)=r p(y)\), implicit differentiation gives the limit
\[
 H_y(l,k)/p'(k)+r H_x(l,k)/p'(l).
\]
Direct derivatives give \(0,-12-9r/2,24\) at \((2,2),(4,1),(4,2)\).
The common retained endpoint gives a zero limit for the two adjacent
paths. The limit alone does not give the zero direction ratio. The extra path covers zero with strict
opposite endpoint signs for all \(|r|\le1\), including \(r=0\).
At the three non-retained outer endpoints \((1,3),(2,3),(2,1)\)
the signs of \(H\) are respectively \(+,-,-\), giving the claimed
divergences after taking the sign of the moving univariate factor into account.

**Degrees 6 and 8.** The whole grid checks give 25 and 42 nodes, full ranks
and respectively \(H(D-2,2)=-1\), \(H(D-2,3)=D-4\) in each degree.
On all of these paths the one-sided inverse exists up to the gap maximum
by Rolle interlacing. Equality of capacities is harmless because only continuity
at a critical value is used. Exterior and reflected
gaps have the needed capacities by the shift identity. The strict chart
bounds in SMALL.md follow since an inverse from a fixed root never reaches
the next root. Both grid forms have no common curve or point at infinity.

## The cell test and degrees 7, 9 through 999

At a corner of the truncated cell, dividing by the cutoff parameter leaves
the three nonnegative leading coefficients \(A_t,A_j w,A_k(1-w)\).
Their sum is uniformly positive even when one \(A\) vanishes. The only possible
zero coefficient in a cyclic cell comes from a zero coordinate, and two zero
coordinates would force the third to be \(D\), outside the allowed root list.
An open edge has at least one nonzero component. Pure corners outside
the root range have a nonzero limiting value on their own axis. Thus corner
chords and side paths can indeed replace the boundary away from the target.
Replacing each chord by the two segments through its vertex adds a loop of
the same boundary orientation as the triangle, enclosing the target precisely
at a strong corner. A chord on an opposite side cuts off the full triangle,
one on an adjacent side cuts off none. This proves the claimed winding rule
even when chords intersect. All realized preimages can be taken in the open
cell. Relative signs come from the parity of the root indices, with the
common factor from a negative step canceled projectively.

**cones.py** independently reconstructed signs, cell rows, two-support
checks and the full positive-octant argument for 992 degrees. It represents
each task as a cone of closed homogeneous halfspaces, enumerating all its
extreme rays by cross products, instead of clipping ordered polygons.
The orthant makes every nontrivial cone pointed. A nonnegative cone meets
the positive octant precisely when each coordinate occurs positively on
some extreme ray. The same cross-product construction covers rays and
two-dimensional cones. Each chosen strict region is removed by sending
the reversed closed inequalities, in order, to child tasks. Equality is
preserved, and any dropped redundant constraints can only enlarge the search.
The only floating division ranks choices. All acceptance and exclusion
predicates are integer tests. The full log has 71,465 nonempty tasks including
the allowed exceptional cones and rays. No exceptions outside degrees 7 and 9
were used. The two projective sign patterns suffice by cyclic rotation.
The common zero checks for both cyclic and pure kernels are valid, including
the coordinate-zero cases. At infinity the cyclic leading monomials force
at most one nonzero coordinate, incompatible with zero coordinate sum.

For the exceptional pure directions, small.py verifies the two strict
degree-seven brackets and both exact \(T\) comparisons. On \((1,2)\) the
logarithmic derivative is strictly decreasing and negative at \(3/2\),
since its first four terms there cancel and the rest are negative. Thus
\(M_1/M_0\le (3/2)/(D-3/2)<D/T\). On the first branch in
../ref-plane-den/REVIEW.md, \(1-b-(D-1)c>0\) even at the largest allowed
\(b,c\), and the sum first decreases because \(t\) decreases. In the
second branch \(cT<M_0\), \(y\ge-1/2\), and \(z>0\) at the terminal time,
so the inequality at that end is strict even at equality \(c=M_1/D\).
For the negative two-support exceptions \(s=1\) yields ratio \(-1\);
at \(s=0\), \((D-x)/x\) covers the two remaining magnitudes on the
strict exterior intervals since \(\binom{D-1}{2}>D+1\). The positive lists
are disjoint. The cyclic two-support path also has strict limits zero and
infinity, with precisely the listed integer exceptions.

## The unbounded tail

I checked the minimizer and tiny-coordinate proofs for \(D\ge1000\).
Prescribed parities can be rounded by rounding two indices within one unit
of \((D-1)/3\) and setting the last by the sum. At a threatened upper or lower
bound the differences of extreme indices exceed \(0.085D-2.5\) or
\(0.1175D-3.5\), respectively. Either makes the cost-reducing exchange
strict. The growth estimate is exact at 1000 and propagates because
\((31/20)^2>(1001/1000)^{125}\). The positive-cell comparison, scaled by
\(k_i+1\), is \((D-2)B_i-k_i\sum B-B_{i+1}\). The sum is \(-2\sum B\).
For the adjacent negative cell every other corner has left term less
than the selected right term by the strict bound
\(390^2/(609\cdot255)<1\).

For the small third component, constants.py compares the threshold lists
directly from the combinatorial formula, including both initial entries.
It clears positive denominators and verifies the sign coefficientwise in
\(D-D_0\). Both list pairs are disjoint already for \(D\ge11\), and all
cross-list ratios exceed \(1+1/(2D)\) in the larger-over-smaller orientation
for \(D\ge1000\). Degree 10 is checked directly by cones.py. The squared
neighborhood factor \((1+1/(5D))^2\) is smaller. Therefore an internal
endpoint gap exceeds \(1/(5D+1)>1/(6D)\), whereas the third term is at most
\(1/(24D)\). At the off-edge corner its bound is \(1/120\) when all coordinates
are positive. When the edge starts at \(i=0\) the infinite term is the third,
and when it ends at \(j=1\) the infinite term is the first. In the positive
cell this still gives two strong corners, and the negative cell has none.
The two projective signs on either side account for both third signs.

## Degrees outside the displayed range and scope

For \(D=1\) the requested count is zero. For \(D=2\) three collinear
interior points force their whole line segment, and three noncollinear
points can be moved to the unit right triangle and defined by
\(x(x-1),y(x+y-1)\). For \(D=3\) I checked the seven-point argument
in ../../equations/equations.tex, lines 1044–1097 and 1158–1196.
Four collinear or seven on a smooth conic violate admissibility via the
interior arc. Three collinear or six on a conic admit the stated reducible
first cubic and compatible second cubic, matching first derivatives in
the tangent case. With no three collinear and no six on a conic, the two
cubics singular at different prescribed points cannot be proportional.
A shared line would leave proportional conics through at least five
points. A shared conic would leave proportional lines through at least two.
This also excludes complex components. The two singular contributions and
five remaining points exhaust the nine intersections.

All checks used local files, single-process native macOS arm64 Python 3.14.4,
standard library, no network. The finite computations are exact certificates
together with the mathematical arguments. I did not use a formal proof assistant. No general classification for other node counts, higher dimensions,
or perturbations was tested. The independent scripts can be run in this
directory in sequence.

    nice -n 15 python3 -IBS simple_lower.py
    nice -n 15 python3 -IBS lower.py
    nice -n 15 python3 -IBS bezout.py
    nice -n 15 python3 -IBS small.py
    nice -n 15 python3 -IBS constants.py
    nice -n 15 python3 -IBS cones.py 7 999

The corresponding .log files are retained. The source verifier replays are
verify_*.log, and replay.log identifies the reviewed revision. The final cones.py keeps
all three orthant inequalities in each task. Its cones-replay.log matches
cones.log byte for byte. Files under exploration/ are preliminary trials only.
One restricted candidate family there failed to cover a degree-25 direction.
The full family includes central cells and certifies that degree.
