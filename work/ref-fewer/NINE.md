# At most nine interior points need at most three cubics

**Theorem.** Suppose a finite subset \(S\) of the interior of a closed real three-simplex \(D\) is the common zero set on \(D\) of polynomials of total degree at most three. If \(|S|\le9\), then at most three such polynomials suffice. Extra zeros outside \(D\) are allowed.

Here and below homogenize to cubics in real projective three-space and restrict back to the original affine chart. A projective coordinate change used in the proof is a linear substitution on homogeneous coordinates. It does not impose any condition on the position of the original affine chart.

We use the planar argument in `../../equations/equations.tex`, lines 839–992, in the following form. A collection of at most seven points of a real projective plane, with no four on a line and no seven on a conic, is the exact real projective intersection of two cubics. This is the construction in lines 954–991, including the two singular cubics in the last case. For eight points with these same incidence bounds, the evaluation rank is eight by lines 935–952. The two basis cubics have no common component even over the complex numbers. A shared line would leave conics through at least five of the points, necessarily proportional. Indeed five with no four collinear determine a unique conic, using a line through a triple when present. A shared conic would leave proportional lines through at least two points. Thus there is at most one extra real intersection by Bézout. For arbitrary nonempty coplanar admissible data, two plane cubics give the common real projective zero set of the full plane kernel, by the same manuscript proof.

Finiteness and interiority exclude four collinear points, since every defining cubic would contain the line. They also exclude seven on a plane conic. A reducible conic would give four collinear points. A nonsingular real conic with seven marked points would be contained in every cubic by restriction to a binary sextic and has an arc in the simplex. If all the data are coplanar, take the plane equation and two lifts of the planar equations. Restrictions of the given defining equations show that any extra planar base point lies outside \(D\). The empty set is immediate.

In the noncoplanar case pad to nine points if necessary by choosing additional points outside \(D\), one at a time off every plane determined by noncollinear triples and off all joining lines of the current list. These finitely many exclusions are possible in the open exterior. They preserve the two incidence bounds. Any plane containing at least five marks now contains only original points, since deleting the last added point there would leave at least four, including a noncollinear triple. We refer to the padded list as the marks. We need recover just the original marks on \(D\).

## A projection construction

Let \(p\) be a projective center, either one of the marks or outside \(D\). Write the coordinates as \([w:y]\) with \(p=[1:0]\), and project all other marks onto the plane of directions \([y]\). Assume the distinct resulting directions \(Y\) number at most eight, no four are collinear and no seven lie on a conic. Use the construction in one of these cases.

1. Every direction is single.
2. Exactly one direction \(d\) is double or triple, and \(p\) is exterior to \(D\) and is not a mark.

When there are eight directions, assume in addition that **the marks on single directions** are not all coplanar. Lift the two planar cubics as cones with vertex \(p\). At most one extra direction \(r\) occurs, and only for eight directions.

Choose a nonzero representative \(y_i\) for each direction and write the marks above it as \([s:y_i]\). At a single direction denote the height by \(s_i\). We will use a quadratic \(Q_0(y)\) vanishing on \(r,d\) when present and nonzero on each single direction. These latter requirements avoid a finite union of proper linear subspaces, since products of lines separate any one point from at most two others.

If \(r\) is present, let \(\lambda\) be the unique relation up to scale among the nine evaluations on plane cubics. All its entries are nonzero. Indeed the full nine satisfy the same incidence bounds since four on a line or seven on a conic would force a common component. Hence any eight evaluations are independent. Require also
\[
  \sum_{i\,\mathrm{single}} \lambda_i s_i Q_0(y_i)\ne0.
\]
This excludes just one more proper subspace. Otherwise the coefficient list \(\lambda_i s_i\) on the single directions could be extended with coefficients at \(r\) and at \(d\) if present to a relation among the quadratic evaluations. This follows by factoring a functional vanishing on the joint kernel through evaluation at those one or two directions. All quadratic relations are of the form \((\lambda_i L(y_i))_i\) for a linear form \(L\). These give relations by multiplication and have dimension three, the nullity for the nine evaluations since no conic contains the nine. We would have \(s_i=L(y_i)\) for all single marks, contradicting noncoplanarity.

Add a third equation as follows. In each formula \(C(y)\) is a homogeneous cubic prescribed at the directions in \(Y\), which is possible by independence in degree three. For fewer than eight one may extend the tuple generically to eight respecting the incidence bounds.

* For single directions only use \(w Q_0(y)+C(y)\) with \(C(y_i)=-s_i Q_0(y_i)\). If present, \(C(r)\ne0\) by the displayed inequality.
* For a double direction use \(w^2 L(y)+w Q(y)+C(y)\). Choose \(L(d)=1\), \(L(r)=0\) if present. Over \(d\) prescribe the monic quadratic with the two required roots. Take \(Q=Q_*+tQ_0\) with the prescribed value at \(d\) and value zero at \(r\) if present. Prescribe \(C\) elsewhere to obtain the single roots. For large positive \(t\), \(C(r)\ne0\) when required, since the coefficient of \(t\) there is nonzero by the inequality. On a single direction with \(L\ne0\), the second root tends projectively to \(p\), hence lies outside the closed simplex. When \(L=0\), the equation is eventually linear of nonzero slope.
* For a triple direction use \(w^3+w^2L(y)+wQ(y)+C(y)\), prescribing the monic cubic at \(d\). Here \(|Y|=7\), so there is no \(r\). Set \(Q=Q_*+t Q_0\), taking \(Q_0\) positive off \(d\) by a sum of two squares of independent linear forms vanishing there. Prescribe \(C\) for the single roots. The derivative in \(w\) is everywhere positive on each single direction for large positive \(t\).

The vertex is harmless, and is included whenever it is a mark in the first case. These three equations recover the required set on \(D\).

## At most four marks in any plane

We first check a fact about projection from a point moving on a fixed secant \(M\) of two or three marks. Choose a general point of \(M\) exterior to \(D\) and different from all marks. All marks off \(M\) project distinctly, with a single additional direction \(d\) accounting for the marks on \(M\). No four directions are collinear. Any offending plane through the center containing at least four marks off \(M\) is one of finitely many planes not containing \(M\). A plane containing \(M\) and three further marks is excluded by hypothesis.

**No seven directions including \(d\) are on a conic for a general such center.** Fix the six off-line marks in question. Two lying in the same plane through \(M\) would give three collinear projected points including \(d\), impossible on a conic through seven with no four collinear. Otherwise take \(M=\{x=y=0\}\), the six marks \([1:y_i:z_i:w_i]\) with \(y_i\) distinct, and project as \([x:y:z+t w]\). The center runs through a dense affine chart of \(M\).

In \(\mathbb R^6/V\), with \(V=\langle 1,y,y^2\rangle\) and pointwise operations on columns, a conic through the seven directions requires
\[
             [z+t w],\qquad [y(z+t w)]
\]
to be dependent. If this holds identically in \(t\), the two-column pencil of matrices has rank at most one throughout. It has a common nonzero kernel vector or all its images lie in a fixed line. To see this, write the two coefficient matrices of rank one as outer products. If both pairs of factors are independent the sum has rank two. A zero coefficient matrix is immediate.

A common kernel gives a nonzero linear polynomial \(l(y)\) of degree at most one such that \(lz,lw\in V\). If it never vanishes at the six values, multiply each row of \((1,y,z,w)\) by its value there. The result has rank at most three, contradicting noncoplanarity of the six. If \(l\) has one zero among the six, both quadratic interpolants vanish there too. On the other five points \(z,w\) are affine functions of \(y\), giving a forbidden line.

In the common image case \([z],[w],[yz],[yw]\) lie in a space of dimension at most one. A nontrivial combination of \(z,w\) belongs to \(V\). If affine it already gives coplanarity. Otherwise multiplication by \(y\) shows the common line is spanned by \([y^3]\). Then \(z,w\) are interpolated by cubics, as are \(yz,yw\). Injectivity of evaluation in degree four at six distinct arguments makes \(z,w\) quadratics. Again the six points are coplanar. This proves the fact, since a nonidentical polynomial condition excludes only finitely many centers on the line.

If three marks are collinear, take their line as \(M\). All seven projected directions include \(d\), so the projection construction applies.

Suppose now no three marks are collinear. Call a coplanar four a quartet. If for some mark \(p\) the quartets containing it have intersection exactly \(\{p\}\), project from \(p\). The eight directions are distinct with no four collinear. Any seven contain a collinear triple, from a quartet avoiding the omitted point. Thus no seven are on a conic. The marks off the center span space.

Otherwise the quartets are unions of designated disjoint pairs. Indeed two distinct quartets meet in at most two points since no three are collinear. Each mark in multiple quartets has a unique companion common to them. That companion in turn can have only the original mark as its common companion. Pair the marks belonging to just one quartet within that quartet, where the number left to pair is even. Marks outside the quartets are left unpaired.

Since there are nine marks there is an unpaired mark. Take \(M\) through it and another mark. For the other endpoint choose a member of a designated pair if any exist. The remaining seven marks \(T\) thus contain at most three full pairs and at most three quartets. The projected seven from \(T\) cannot lie on a conic identically as the center moves on \(M\). Pick a triple in \(T\) not contained in any quartet of \(T\) and whose complement in \(T\) is not a quartet. At most \(3(4+1)\) of the 35 choices are forbidden. Its plane meets \(M\) at a point \(p_0\). Project just \(T\) from \(p_0\). The three projected points are distinct, since a line through two of the seven meeting \(M\) would give a quartet containing the unpaired mark. Their images lie on a line with none of the other four. Any conic through the seven images would have to contain that line, so the remaining four would project to a line, contradicting that they do not form a quartet. This specialization suffices even if \(p_0\) itself is a mark on \(M\). The rank condition for the seven projected conic evaluations is algebraic on the pencil. A general exterior center now works, by this check and the previous fact for every seven including \(d\).

## At least five marks in a plane

Take a plane \(U\) with the maximum number of marks. Write \(A\) for those on it and \(T\) for those outside. Then \(1\le |T|\le4\). Let \(F,G\) be the planar cubic pair defining \(A\) on the simplex section. Such a pair exists by the planar argument and the restrictions of the original defining equations. Use the same letter \(U\) for a linear defining form.

If the representatives of \(T\) are linearly independent, complete them to four independent points off \(U\), adding the new points outside \(D\). In the affine chart \(U=1\) make them the four vertices \((x,y,z)\in\{\pm1\}^3\), \(y=xz\). These vertices are affinely independent. The quadrics
\[
 Q_1=x^2+y^2+z^2-3,\qquad Q_2=x^2-1,\qquad Q_3=y-xz
\]
have precisely the four vertices as real zeros and nonsingular joint derivative there. Homogenize them with \(U\) and extend \(F,G\) to vanish on the four by adding \(U^2\) times linear forms to any lifts. Use
\[
      U Q_1,\qquad U Q_2+\varepsilon F,\qquad U Q_3+\varepsilon G .
\]
For small nonzero \(\varepsilon\) the only off-plane zeros are the same vertices. In the chart these zeros are on a fixed compact sphere. At each vertex the implicit function theorem gives local uniqueness and the vertex persists exactly. Compactness excludes a further sequence of zeros as \(\varepsilon\to0\). On \(U\) we recover the prescribed planar pair.

If \(T\) consists of three collinear points on \(M\), then \(|A|=6\). The plane cubic pair can be chosen to cut out exactly \(A\) projectively. At \(M\cap U\) at least one of the pair is nonzero, since four marks cannot be collinear. Prescribe both restrictions on \(M\) as multiples of the binary cubic cutting out \(T\), matching the values at the intersection. Such extensions exist by correcting any lifts with \(U\) times quadrics. Use these two forms and \(U\) times a sum of squares defining \(M\).

The remaining case has five marks on \(U\) and four in \(T\), lying in a second plane \(W\). Write \(N=U\cap W\). It contains at most one mark by maximality.

If \(N\) contains none, use an exterior center in \(W\) on a secant \(M\) of \(T\) and project to \(U\). The images from \(W\) lie on \(N\). If a triple of \(T\) is collinear take its line for \(M\). Its intersection with \(N\) cannot be on a triple line of \(A\), since that would give six coplanar marks. Otherwise choose a pair from \(T\) with the same avoidance. There are at most two triple lines of five points with no four collinear, since their complementary pairs are disjoint. The three secants through one of four points with no three collinear give three distinct intersections with \(N\).

Besides the fixed direction \(M\cap N\), one or two images on \(N\) move with the center. For a general choice they are distinct and avoid all intersections of triple lines of \(A\) with \(N\), and the unique conic through \(A\) meets \(N\) in at most two points, which they can avoid as well. This gives no four collinear. A conic through seven would either contain three on \(N\), forcing the four others collinear, or would contain all of \(A\) and a moving point. Both are impossible.

Finally suppose \(N\) contains the mark \(s\). Then each plane contains five marks. If either five contain a collinear triple, swap the planes if needed so a triple line \(M\) lies in \(W\). Project from a general exterior point of \(M\) onto \(U\). If \(s\notin M\), the point \(M\cap N\) again misses all triple lines of \(A\), by maximality. If \(s\in M\), this direction is \(s\) itself. The other moving images on \(N\) avoid all unwanted incidences as before. There are seven directions, three on \(N\), with no four collinear, hence no seven on a conic.

If neither five contain a collinear triple, choose \(q\in A\setminus\{s\}\) and \(b\in T\). Project from a varying point of \(qb\) onto \(U\). In the affine chart of \(U\) with \(N\) at infinity and \(q\) the origin, the three moving images have the form \(t d_i\) for three fixed noncollinear vectors \(d_i\) giving pairwise distinct radial directions. Indeed the projection is a perspectivity fixing \(N\) pointwise and sending \(b\) to \(q\), so its changes are homotheties about \(q\). There is no permanent collinearity of four images. Such a line would have to contain two of the fixed points off \(\{s,q\}\) and two moving points, and the line through two moving points varies since it misses \(q\).

For a general parameter, no seven of the eight images are on a conic. A subset containing all five fixed images would have to lie on their unique nonsingular conic, impossible identically. Every other seven contain all three moving points and four fixed ones. If the conic condition held identically, take \(t\to0\) and pass to a limit of conics normalized to unit coefficient norm. The limiting conic is singular at \(q\). Its constant term vanishes by continuity, and subtraction of the evaluations at \(t d_i\) and \(t d_j\) followed by division by \(t\) forces its linear part to vanish because the differences span. At least three of the four fixed points are other than \(q\), with no two on a line through \(q\). A nonzero binary quadratic cannot vanish in three distinct directions. This contradiction excludes an identity. Thus the finite exceptional parameters can be avoided by an exterior center.

In these coplanar-four cases all applications of the projection construction with eight directions have seven single marks. They cannot be coplanar by maximality. This completes the proof.

## Scope of verification

This is a hand proof using the cited local planar result, elementary projective geometry, Bézout for two plane cubics, compactness and the implicit function theorem. No numerical experiment, assumption of generic position on the original data, or claim about sets of size ten or more is used. Choices called general exclude only finitely many points of a projective line or proper linear conditions on coefficients. An exterior arc exists on each line since the original simplex is compact in an affine chart. The construction permits extra roots outside that simplex, as required at manuscript lines 98–111.
