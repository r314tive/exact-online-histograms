# Ten marks and large coplanar subsets

These are additional hand arguments, separate from the review of FIFTEEN and NINE. All marks are distinct interior points, admissible by cubics. I have not finished all ten-point cases. In particular these notes do **not** justify stating \(m_{3,3}\ge11\).

## Six or more coplanar

Let \(A\) be a maximal coplanar subset on \(U\). If the remaining points have independent representatives, NINE lines 64–74 work verbatim for ten. The coplanar case itself uses the planar argument. For seven in a plane and three on an outside line use NINE line 76, since the seven have an exact projective defining pair. This leaves only six in a plane with the remaining four coplanar on \(W\). The line \(N=U\cap W\) has at most two marks.

If \(N\) contains two marks, both planes have six. Each six-point data set has an exact projective planar pair of cubics with linearly independent restrictions to \(N\). To see this, write the two marks on the line as \(s,t\). Choose a first cubic by the following construction.

* With no triple, take the conic through five including \(s,t\) and join the omitted point to a point of the conic off \(N\). The joining line meets \(N\) off the marks.
* For a triple on a line avoiding \(s,t\), the remaining three are \(s,t,u\). Use that triple line, the line \(su\), and the line joining \(t\) to a point of the triple. The triple line meets \(N\) off the marks.
* For a triple on a line through \(s\), the remaining three are \(t,u,v\). Use the triple line, \(tu\), and \(vx\) for a triple point \(x\ne s\) selected so that \(vx\) misses \(t\). There is such a choice as the two options for \(x\) cannot both be on \(tv\). This last line also misses \(s\).

In each case the planar pieces lemma gives the second cubic and exact projective intersection. The first restricts to a nonzero binary cubic on \(N\) with a third root away from the marks, where the second is nonzero. Their restrictions are therefore a basis of the two-dimensional space of binary cubics through \(s,t\). Change basis on one plane to match the other. The matching pairs lift to spatial cubics by correcting along the defining linear form of the first plane. Use these two cubics and the product of the two plane equations. This is exact projectively.

## Maximum five coplanar, with a collinear triple

Use an exterior general projection centre along a triple line \(M\) as in TEN-NOFIVE. No four directions can be collinear for a general centre since no plane contains \(M\) and three more marks. NINE lines 40–52 still exclude seven on a conic including the distinguished direction for general centre. For the other seven marks \(T\), a triple among them excludes a conic immediately. If five are coplanar, project onto that plane. Their unique nonsingular conic cannot contain the image of another mark for all centres, since that image moves along a line. If no pair in \(T\) has joining line meeting \(M\), use the same seven-point quartet specialization as in TEN-NOFIVE. This leaves the following calculation for at least one such pair, no five coplanar in \(T\), and no collinear triple in \(T\).

Write the seven as \([1:y_i:z_i:w_i]\) with \(M=\{x=y=0\}\), projecting to \([1:y_i:u_i]\) for \(u_i=z_i+t w_i\). Equal \(y_i\) form pairs at most. Assume the seven images lie on a conic identically in the parameter. For general centre it is nonsingular and avoids \(d=[0:0:1]\) by the earlier argument including \(d\). At one equal pair put \(y=0\), and shift \(z,w\) by constants so that the two projected heights are \(0,\delta(t)\) with nonzero linear polynomial \(\delta\) of degree at most one. After normalizing the coefficient of \(u^2\), the other five equations read
\[
         u_i(u_i-\delta(t))/y_i=a(t)+b(t)y_i+c(t)u_i.
\]
The four columns \(1,y,z,w\) on these five are independent. Expanding in their fixed basis shows that \(a,b\) have degree at most two and \(c,tc\) each have degree at most two, hence \(c\) has degree at most one. Completing the square now gives new spatial coordinates \(z',w'\) by affine shifts in \(y\) and a symmetric two-by-two matrix \(R(y)\) of quadratic polynomials with
\[
        R(y_i)=v_i v_i^t,\qquad v_i=(z'_i,w'_i)^t.
\]

If there are at least five distinct arguments, \(\det R\equiv0\). Factoring over \(\mathbb R[y]\) by unique factorization gives \(R=h aa^t\) with a primitive polynomial vector \(a\). Either \(a\) is constant, giving coplanarity, or it is linear and \(h\) is a positive constant, placing all seven on the two lines \(v=\pm\sqrt h\,a(y)\). Neither is possible. Thus there are three equal pairs and a singleton. The same factorization excludes the identically zero determinant, so its four roots are distinct and simple.

Choose now the centre on \(M\) where the first pair collapses. The conic equation in the shifted coordinates is
\[
                       u'^2=b^t R(y)b
\]
with \(b\) the nonzero projection vector annihilating the first pair's vector. The binary quadratic on the right has a simple zero at that pair's argument. Indeed the derivative of \(\det R\) is nonzero there and the adjugate at a rank-one matrix is a nonzero multiple of \(bb^t\). Thus the conic remains nonsingular. It avoids \(d\). At most two pairs collapse, as the binary quadratic has degree two. The directions consist of five or six points on the conic plus \(d\), with no four collinear and no seven on a conic. The centre might be one of the original marks on \(M\). The next argument assumes it is not. Any of the three pairs may be used for this choice.

For an unmarked centre (possibly interior) use two cone cubics defining the directions exactly. For a third use a monic cubic in height \(w\), prescribing the full triple at \(d\) and a monic cubic on each double with one prescribed root repeated. The at most three directions with multiple marks are noncollinear, since the double directions have distinct \(y\). Thus the coefficients of \(w^2,w\) can be interpolated by a linear and a quadratic form respectively. Add a large positive multiple of a quadratic to the coefficient of \(w\), chosen zero at those directions and positive on all singles. On the conic take a binary quartic with double roots at the one or two double directions, using a positive quadratic to fill any remaining degree. Lift it and adjust its value at \(d\) by the conic equation. The constant term interpolates independently on all directions. Strict monotonicity on all single lines follows as in NINE. The vertex is excluded by the monic term.

For a marked centre, instead the direction \(d\) is double and all other multiple directions are double. Use a quadratic instead of a monic cubic in height, with linear leading coefficient. A second root on a single direction would tend to the vertex, which is **not** sufficient to exclude it for an interior marked centre. Consequently the preceding proof covers only the case where at least one of the collapse centres is unmarked. The case where every collapse centre is a mark is not settled by this argument.

## Work remaining

The unconditional range remains 10 through 15. The no-five proof and the extensions here are independent handwritten proposals, with no second review or proof assistant verification. The principal unhandled families are a maximal plane of five without a triple, the exceptional collapse issue above, and six plus four coplanar with zero or one mark on the intersection. No claim is made about cardinalities 11 through 14.
