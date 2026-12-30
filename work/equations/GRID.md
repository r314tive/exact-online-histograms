# A cyclic cubic with exactly sixteen simple zeros

This is an independent replacement for the sixteen rational nodes with denominator 250 in the simplex article. It does not replace the stability argument in the current draft. All coordinates in a small affine chart are now −1, 0 or 1.

For x, y, z take g(t)=t³−t and
\[
 h(x,y,z)=xy(1+y)+yz(1+z)+zx(1+x)+2xyz.
\]
The three coordinate copies of g and h vanish together precisely at the following 16 grid points. Seven are the origin and the signed coordinate vectors. Six have support two, with the head of the corresponding cyclic edge negative and the tail arbitrary. Three have two negative coordinates and one positive. This follows by substitution. The leading cubes rule out any further projective zeros. The derivatives of the first three equations at these points form a nonsingular diagonal matrix.

Every cubic on the grid can be reduced by the first three equations to individual degrees at most two. Vanishing at the first seven points removes every pure term and the constant. The six edge points then leave just the three cyclic terms \(xy(1+y),yz(1+z),zx(1+x)\), and \(xyz\). At each of the last three points the coefficient of xyz must be twice the coefficient at the corresponding incoming edge. Hence these four equations span the entire degree-three kernel.

For a nonzero direction (a,b) in 3+1 coordinates we realize a nonzero multiple in the box \([-2,2]^3\). If a=0, take (1,1,1). Otherwise rotate the indices to put a largest absolute entry at x and take \(t\) from zero to \(2/(3\sqrt3\,a_x)\). Solve \(g(x)=ta_x\) starting from −1 and from zero. The two branches meet at \(-1/\sqrt3\). For y and z take the rightmost roots of \(g(y)=ta_y,g(z)=ta_z\), starting from 1. They are continuous throughout the chosen segment, including ties. On the joined path \(h-tb\) has opposite signs at the two ends, since \(h(-1,1,1)=-2\) and \(h(0,1,1)=2\). A zero therefore occurs at \(t\ne0\). Thus any three degree-three equations through the 16 points have an additional real zero in the box. A rational affine contraction places the box inside any simplex.

# A planar quartic with exactly twelve simple zeros

Use \(u(t)=t(1-t)(2-t)\), \(c=8/5\). The three equations are
\[
 (c-x)u(x),\quad (c-x)u(y),\quad
 h=(200x+5y)u(x)+(770y-48x)u(y)-(1-x)(2-x)(1-y)(2-y).
\]
On \(x=c\) we have
\(25h=2(5y+1)(7y-5)(11y-6)(25y-51)\).
All four roots are distinct, rational and inside \([-3,3]\). The eight other zeros are the nonzero vertices of \(\{0,1,2\}^2\). At infinity the leading form of the first polynomial forces \(x=0\), after which the last forces \(y=0\). At each finite zero the gradients span dimension two. The kernel proof with the weights \(1,-2,1\) works unchanged. On the boundary of the small square of radius \(1/4\)
\[
h\ge (21\cdot 200/16 -45(5+48)/32)/16 - (45/16)^2 =1965/512>0.
\]
The first two components have the required face signs, and the sole common zero there is the origin with \(h(0,0)=-4\). The cube obstruction applies.

In both cases the number of degree-D equations is therefore n+1 on a suitable small copy within the given simplex. No claim of minimal cardinality or bibliographic priority is made.
