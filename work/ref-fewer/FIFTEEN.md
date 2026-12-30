# Fifteen points can require four cubics

**Theorem.** In any real three-simplex there exist fifteen distinct rational interior points that are defined by rational polynomials of total degree at most three and cannot be defined there by three real polynomials of total degree at most three. In fact the lower bound holds on a nonempty open set of fifteen-point configurations. The proof uses real limiting configurations. It gives existence, without a proposed small rational tuple.

Here the criterion is from `../../equations/equations.tex`, lines 198–213. For a basis of five real cubics through the fifteen points it suffices to show that the evaluation vector on a bounded region disjoint from the points meets every real vector two-plane in \(\mathbb R^5\). In what follows a cubic may have lower terms. Homogeneous forms in three variables are used on a projective plane of **directions**. The spatial space of the fifteen points is affine three-space.

## 1. A real cubic curve and a loop

Use homogeneous plane coordinates \(X=(x,y,z)\), with \(e=(0,0,1)\). Fix \(m=1/4\) and put
\[
 L=z-mx,\quad J=x^2+y^2-z^2,\quad R=Lz+J/2,\quad
 h=LJ+\eta x(x^2-y^2).
\]
The quadratic \(R\) is positive definite. Choose \(\eta>0\) sufficiently small and fix it. The cubic \(C=\{h=0\}\) is smooth over \(\mathbb C\), hence irreducible. At \(\eta=0\) the two transverse crossings \(L=J=0\) are nonreal, and the perturbing term is nonzero at both. In coordinates \((L,J)\) near each, a singularity of the perturbation would imply both coordinates are \(O(\eta)\), incompatible with the equation. Away from the crossings use compactness. Its real part consists of an oval \(O\) near \(J=0\) and a component \(T\) near \(L=0\) by the implicit function theorem and compactness. Represent \(O\) by \(z=1\). There \(L>0\), and the disk bounded by \(O\) has negative \(h(x,y,1)\) in its interior. All three intersections of \(L=0\) with \(C\) are simple, real, on \(T\).

The six points \(B=C\cap\{R=0\}\) are distinct and nonreal. Indeed on the nonsingular complex conic \(R=0\) the equation becomes \(-2L^2z+\eta x(x^2-y^2)=0\). At zero parameter the two simple zeros on \(z=0\) persist and each double zero on \(L=0\) splits since the perturbation is nonzero and \(z\ne0\) there. In particular \(L\) is nonzero on \(B\).

Consider on \(O\) the vector
\[
       \Phi(u)=L(u)u-R(u)e,\qquad u=(x,y,1).
\]
Here \(\Phi=(xL,yL,\eta x(x^2-y^2)/(2L))\).

* Every nonzero linear functional takes both signs on \(\Phi(O)\). If \(a\Phi_x+b\Phi_y+c\Phi_z\ge0\), the two points \(u_\pm=(0,\pm1,1)\) give \(b=0\). The first derivative there in \(x\) gives \(a=c\eta/2\). The expression reduces to \(c\eta x(L^2+x^2-y^2)/(2L)\), taking opposite signs at \(x=\pm1/2\) for small \(\eta\), unless \(c=0\).
* For any direction \(p\) on \(O\), projection of this loop to \(\mathbb R^3/\mathbb R p\) avoids zero and has winding number of absolute value one. Indeed subtract \((p_x,p_y)\Phi_z\) from \((\Phi_x,\Phi_y)\) in the chart \(p_z=1\). This is uniformly close to \((xL,yL)\) on the oval.
* The same projection assertion holds for \(p\in T\) except \(p_*=[0:1:0]\). For \(p\ne p_*\) on \(T\), \(p_x\ne0\) and \(\rho=p_z/p_x=m+O(\eta)\) uniformly, by the equation of \(C\) and separation from \(J=0\). Use quotient coordinates \(\Phi_z-\rho\Phi_x\) and \(\Phi_y-(p_y/p_x)\Phi_x\). The first has strict sign opposite to \(x\) away from zero and two simple zeros at \(u_\pm\). The second has values \(\pm1\) there. This gives winding number of absolute value one.
* For \(p_*\) the projection in coordinates \((x,z)\) vanishes exactly at \(u_\pm\), with the same nonzero tangent \((1,-\eta/2)\) using \(x\) as parameter. Write \(n=(\eta/2,0,1)\), a normal to that tangent annihilating \(p_*\).

## 2. Interpolation identities

Work with forms modulo \(h\) and write \(V_d\) for the degree \(d\) part. Thus \(\dim V_d=3d\) for \(d\ge1\). Evaluate on \(B\) using fixed complex representatives paired by conjugation. The conjugation-compatible value space is six-dimensional over \(\mathbb R\). In degrees at least three evaluation surjects onto it, since on the conic we have all binary forms of twice the degree. In degree two it has rank five, with a unique relation \(\lambda\) up to scale having all entries nonzero. Use a real-valued relation on conjugation-compatible values, extended complex-linearly. In degrees \(d\ge 2\) the kernel is \(R V_{d-2}\) by dimensions. All divisions on \(B\) below are between values of nonvanishing denominators.

We construct real homogeneous forms \(F,D\) of degrees three and five, a vector \(Q\) of quadratics and a vector \(P\) of cubics with the identity on \(C\)
\[
               F^2 X+F R Q+R^2 P =D(LX-R e).                 \tag{1}
\]
They will have the following properties.
1. \(F,D>0\) on \(O\) in the chosen representatives. The zeros of \(D\) on \(C\) are fifteen simple real points of \(T\), with \(F\ne0\) there. Both \(F,D\) are nonzero on \(B\).
2. \(\lambda(F/L)\ne0\).
3. The two numbers \(n\cdot(2F(u)u+Q(u))\) at \(u=u_\pm\) are different.

Choose \(U\) the product of two lines sufficiently close to \(L\) with six distinct real intersections on \(T\), disjoint from the three intersections of \(L\), with \(U(u_+)\ne U(u_-)\). This is possible by transversality and avoiding finitely many proper conditions. We have \(U>0\) on \(O\) and \(U\ne0\) on \(B\). Choose a cubic \(F_1\) with \(d_1=\lambda(F_1/L)\ne0\), possible by surjectivity. Choose a quintic \(D_1\) with \(D_1 L=F_1^2\) on \(B\), and \(W_1\in V_4\) with \(D_1L-F_1^2=R W_1\) on \(C\).

For a second small parameter \(\delta>0\), put
\[
\begin{split}
 F&=LU+\delta F_1,\\
 D&=LU^2+\delta(2UF_1+R A)+\delta^2D_1,\\
 W&=\delta L A+\delta^2W_1.
\end{split}
\]
Here \(A\) is a cubic to be chosen continuously in \(\delta\) down to zero. Then \(DL-F^2=R W\) on \(C\), and \(\lambda(F/L)=\delta d_1\). Require
\[
       \lambda\left(\frac{(L A+\delta W_1)X}{F}\right)=d_1 e.       \tag{2}
\]
This is a surjective linear system in \(A\) with a known offset. Indeed its linear part has rank three since evaluation of cubics on \(B\) is onto, all weights and \(L/F\) there are nonzero, and no linear form vanishes on all of \(B\). Solve continuously near zero using an invertible minor. Adding \(R\) times any linear form to \(A\) does not change (2).

At \(\delta=0\) use that freedom first to make \(F_1+R A/U\ne0\) at the three zeros of \(L\) on \(C\). Then subtract a sufficiently large positive multiple of \(R L\) from \(A\) so that \(L A<0\) at the six zeros of \(U\) on \(C\). Keep the same additions for small \(\delta\). At each simple zero of \(L\), \(D\) has a nearby simple zero with \(F=-\delta(F_1+R A/U)+o(\delta)\) there, using values at the limiting point in the leading term. At the six zeros of \(U\) the double roots split into two real roots each. In a real local parameter \(U\), divide the equation by \(\delta\) and put \(U=\sqrt\delta\,v\). The limit is \(L v^2+R A=0\) with two distinct nonzero real roots. There \(F\) has nonzero leading term of order \(\sqrt\delta\). These fifteen real roots exhaust the intersection by Bézout and persist on \(T\). Positivity on \(O\) and nonvanishing on \(B\) follow by continuity.

On \(B\) prescribe the quadratic vector
\[
                  Q=\frac{W X-D e}{F}.
\]
Each entry satisfies the unique relation by (2), since \(D/F=F/L\) on \(B\). Lift using a fixed linear right inverse of quadratic evaluation on its image. The vector \(W X-D e-F Q\) vanishes on \(B\), so on \(C\) it equals \(R P\) for a cubic vector \(P\). This proves (1). As \(\delta\to0\) the lifted \(Q\) tends to \(-Ue\) modulo a constant vector times \(R\). The difference of the two numbers in property 3 therefore tends to \(U(u_+)-U(u_-)\), since \(L=R=1\) and \(n\cdot u_\pm=n\cdot e=1\). Fix \(\delta\) small enough for all three properties.

## 3. Fifteen marks and their motion

In affine spatial coordinates \(Y\in\mathbb R^3\), set
\[
       H(Y)=R(Y)-F(Y),\qquad G(Y)=Y+Q(Y)+P(Y).
\]
For a direction \(u\in C\) with \(F(u)\ne0\) put \(t(u)=R(u)/F(u)\), \(Y(u)=t(u)u\). This point is independent of the representative. By (1)
\[
       H(Y(u))=h(Y(u))=0,\qquad
       G(Y(u))=\frac{t(u)D(u)}{F(u)^2}\Phi(u).               \tag{3}
\]
Here \(\Phi(u)=L(u)u-R(u)e\) also off the oval. Take the fifteen directions \(u_i\) of the zeros of \(D\) and the fifteen marks \(Y_i=Y(u_i)\). All are distinct, nonzero and disjoint from the closed positive cone over \(O\).

**Rank calculation.** At the fifteen directions, evaluation in \(V_5\) has kernel exactly \(\mathbb R D\). Indeed a second quintic through them can be combined with \(D\) to vanish at one more point, forcing divisibility by \(h\) by Bézout. In degrees at least six the rank is fifteen. Otherwise a relation in degree six could be multiplied pointwise by any linear form to give a relation in degree five, impossible because that relation space has dimension one and no relation is supported at a singleton. Higher degrees follow by multiplying by a form nonzero everywhere on the list. In particular, in degree nine the kernel is exactly \(D V_4\) by dimensions.

The homogeneous cubics and quadratics as functions of \(Y\) have joint evaluation rank fourteen on the marks. Divide values at \(Y_i\) by \(t(u_i)^3\) and multiply by \(R(u_i)\). This identifies their evaluations with \(R V_3+F V_2\) on the directions. This span has dimension fourteen. Its two summands meet in the multiples of \(R F\), by evaluation on \(B\). It does not contain \(D\), since that would interpolate \(D/F=F/L\) on \(B\) with a quadratic. It therefore evaluates injectively at the fifteen directions.

The constant function raises this rank to fifteen. Otherwise we would have
\[
       F^3 = R^2 V+D Z\quad\text{on } C
\]
for some \(V\in V_5\), \(Z\in V_4\), by the degree-nine kernel calculation. On \(B\), \(Z=F L\), so \(Z=F L+R Z_2\) with \(Z_2\in V_2\). Substitution and cancellation of \(R\) give on \(B\)
\[
       Z_2=-W F/D=-W L/F.
\]
But (2) gives \(\lambda(W L/F)=\delta d_1 L(e)=\delta d_1\ne0\), a contradiction. Thus \((G,H,h)\) is a basis of the five-dimensional cubic kernel. The three entries of \(G\) have independent linear parts and \(H,h\) are independent with higher vanishing order at zero.

**A movable constant term.** Put \(\tau=\epsilon^2\), \(\epsilon>0\). Move the fifteen marks smoothly to \(Y_i(\tau)\) on \(h=0, H=\tau\). Their angular velocities along \(C\) are free, since at the marks the radial derivative of \(H\) is \(-t(u_i) R(u_i)\ne0\). Choose fourteen homogeneous quadratic or cubic monomials independent in evaluation, and include the constant for a square system. Correct each component of \(G\) by this system to get \(G_\tau\) vanishing on the moved marks. The constant term can be made
\[
                G_\tau(0)=\tau b_0+O(\tau^2)
\]
for any prescribed \(b_0\in\mathbb R^3\).

To justify this freedom, let \(\mu\) be the unique relation on the fourteen monomial evaluations at the original marks. After the row scaling above it is the unique relation on \(V_5\) at the zeros of \(D\). Its support has at least seven indices. Indeed at most six distinct projective points have independent quintic evaluations, since for each of them a product of at most five lines through the others separates it, with extra nonvanishing factors as needed. The sum of the unscaled entries of \(\mu\) is nonzero by the constant rank calculation. Differentiating the correction equations and applying \(\mu\) shows that the angular velocity at \(Y_i\) for each index in the support of \(\mu\) changes the constant derivative by a nonzero scalar times \(\Phi(u_i)\), using (3) and simplicity of the zero of \(D\). The vectors \(\Phi(u_i)\) on that support span three-space. A linear functional killing all of them would give a quadratic vanishing on at least seven points of \(C\), hence identically zero by Bézout. The identity \(L(X)\ell(X)=R(X)\ell(e)\) is impossible for a nonzero linear form \(\ell\). This proves the claimed freedom.

Choose \(b_0\) a sufficiently large positive multiple of \(e\) so that
\[
        \nabla h(p)\cdot(Q(p)+b_0)<0                         \tag{4}
\]
for all \(p\) over \(O\) with \(R(p)=1\), \(p_z>0\). This holds uniformly since \(\partial_z h=J-2z L<0\) there for small \(\eta\).

## 4. Every two-plane is hit

Around the origin and the compact surface
\[
       \{s u:u\in O,\ 0\le s\le t(u)\},
\]
take a fixed bounded open neighbourhood \(N\) with closure missing all the original marks. Such a neighbourhood exists by separation of the two components of \(C(\mathbb R)\). The surface includes the origin. We prove that for all sufficiently small \(\epsilon>0\), even after moving the nominal fifteen marks by at most \(\epsilon^6\) each in arbitrary directions, every vector two-plane meets the evaluation vector on \(N\).

For such final perturbations use a basis \((\widehat G,\widehat H,\widehat h)\) obtained by correcting \((G_\tau,H-\tau,h)\) in the same fixed monomial system. The corrections are \(O(\epsilon^6)\) in coefficients by invertibility. The rank remains fifteen. In the inner chart \(Y=\epsilon X\), rescale the five entries to
\[
        (g_\epsilon,H_\epsilon,h_\epsilon)(X)
       =(\epsilon^{-1}\widehat G,\epsilon^{-2}\widehat H,
           \epsilon^{-3}\widehat h)(\epsilon X).
\]
Uniformly in \(C^1\) on every fixed bounded set these are
\[
 \begin{split}
   g_\epsilon(X)&=X+\epsilon(Q(X)+b_0)+O(\epsilon^2),\\
   H_\epsilon(X)&=R(X)-1-\epsilon F(X)+O(\epsilon^4),\\
   h_\epsilon(X)&=h(X)+O(\epsilon^3).
 \end{split}                                                    \tag{5}
\]
Suppose a sequence tending to zero has missed two-planes \(K_\epsilon\) in these rescaled coordinates. Pass to subsequences so the two-planes converge to \(K\), and the corresponding planes in the original coordinates,
\[
  \widetilde K_\epsilon=\operatorname{diag}
       (\epsilon I_3,\epsilon^2,\epsilon^3)K_\epsilon,
\]
also converge. All uses of continuity below apply to these arbitrary perturbed sequences.

**An outer test.** A limiting original plane contained in the first three coordinates is impossible. In that case three equations for membership can be taken to converge to \(H,h,\ell(G)\) for a nonzero linear functional \(\ell\) on three-space. Along the outer loop \(Y(u)\), \(u\in O\), the first two have independent gradients by the radial derivative of \(H\) and smoothness of \(C\). Thus their perturbed common zeros contain a nearby loop converging to the given one, by the implicit function theorem on a compact regular level curve. The third equation changes sign there by (3), positivity and the first loop property. This gives a hit in \(N\). In particular if the first-three-coordinate projection of \(K\) has rank two, this test applies by taking convergent bases of \(K_\epsilon\).

**Reduction of the possible inner limit.** If the same projection of \(K\) has rank zero, the equation \(X=0\) for the inner limit has a simple zero, which persists. For rank one take a generator \(p\) of its projected direction with \(R(p)=1\). If \(K\) contains the last coordinate axis it is spanned by \((p,c,0),(0,0,1)\). The limit equations are \(X=t p\) and \(t^2-1=c t\), with simple real roots. Otherwise \(K\) has a basis \((p,0,d),(0,1,b)\). In the inner limit the remaining scalar equation is
\[
            h(p)t^3-dt-b(t^2-1)=0.
\]
If this polynomial is nonzero it has a sign-changing root, using odd degree when present and the opposite signs of the constant and quadratic terms otherwise. A sign change persists because for bounded \(t\) the three equations solving for \(X\) near \(tp\) have invertible derivative. All these hits lie in \(N\) after scaling. Thus we need consider only
\[
       K=\langle(p,0,0),(0,1,0)\rangle,\qquad h(p)=0.
\]

Take a basis \((p_\epsilon,0,d_\epsilon),(v_\epsilon,1,b_\epsilon)\) of \(K_\epsilon\) converging to this one, with \(R(p_\epsilon)=1\) and \(v_\epsilon\) orthogonal to \(p_\epsilon\) for the quadratic inner product of \(R\). If \(a_\epsilon=v_\epsilon/\epsilon\) is unbounded, a subsequence of the original planes tends to a plane contained in the first three coordinates by orthogonality. This was excluded. Pass to \(a_\epsilon\to a\). Let \(\lambda_\epsilon\) be the linear functional given by inner product with \(p_\epsilon\), so \(\lambda_\epsilon(p_\epsilon)=1\) and \(\lambda_\epsilon(a_\epsilon)=0\). Let \(\pi_\epsilon\) be linear quotient maps to \(\mathbb R^2\) with kernel \(\mathbb R p_\epsilon\), chosen to converge to the analogous projection \(\pi\) for \(p\). Membership in the original plane now means
\[
 \begin{split}
    Z_\epsilon(Y)&=\pi_\epsilon(\widehat G(Y)-a_\epsilon\widehat H(Y))=0,\\
    f_\epsilon(Y)&=\widehat h(Y)-\epsilon^2 d_\epsilon
       \lambda_\epsilon(\widehat G(Y))-\epsilon b_\epsilon\widehat H(Y)=0.
 \end{split}                                                     \tag{6}
\]
These functions converge in \(C^1\) on bounded sets to \(\pi(G-aH),h\), respectively.

**The direction \(p_*\).** At \(p=p_*\), equation (6) in the limit has solutions at both \(Y(u_\pm)\) by (3). At least one is simple. On the smooth cone \(h=0\) the projected derivative along the loop is a nonzero multiple of the tangent in Section 1. In the radial direction at \(Y=t u\) the derivative of \(G\) divided by that of \(H\), after applying \(n\), is
\[
            n\cdot(2F(u)u+Q(u))
\]
at the two points. Indeed \(n\cdot G(tu)=0\), \(R(u)=1\), and \(\partial_t H(tu)=-t\). Substituting \(G(tu)=tu+t^2Q(u)+t^3P(u)\) gives the formula. Its two values are different by property 3, so at least one differs from \(n\cdot a\). This proves full rank there. Its perturbed zero persists.

**All other directions.** Choose a sufficiently small fixed \(r>0\) below \(\min_{u\in O}t(u)\). The portion of the cone over the oval from \(r u\) to \(t(u)u\) is a compact annulus in \(N\). It deforms to an annulus on \(f_\epsilon=0\) converging in \(C^1\), keeping the inner loop in \(z=r\). More explicitly, at each \(u\in O\) interpolate the height between \(r\) and \(t(u)\), then vary the angular point in \(z=1\) in the planar normal direction to \(O\). The derivative of \(h\) there is nonzero at all these positive heights, so the implicit function theorem applies uniformly. Since a hit was ruled out, \(Z_\epsilon\) never vanishes on the annulus. Its winding about zero on the two loops must be the same using their common parametrization. The outer winding has absolute value one by (3) and Section 1.

If \(p\in T\) and \(p\ne p_*\), the inner loop at \(\epsilon=0\), divided by \(r\), is uniformly close to \(\pi(u)\) for small \(r\). This loop avoids zero and has winding zero since the projected disk bounded by \(O\) avoids zero. This contradicts the outer winding.

It remains to consider \(p\) over \(O\), choosing the sign with \(p_z>0\). Near the origin the equations
\[
              \widehat G(Y)-a_\epsilon\widehat H(Y)=s p_\epsilon
                                                                    \tag{7}
\]
give a unique branch \(Y_\epsilon(s)\) on a fixed small interval around zero, in \(N\), by the inverse function theorem. The limit left side has derivative the identity at zero. On this whole branch \(f_\epsilon\) must have constant strict sign, or (6) has a solution. That sign is positive. To see it use \(s=\pm\epsilon\). Write \(Y_\epsilon(\pm\epsilon)=\epsilon X_\pm\). By (5) and (7),
\[
       X_\pm=\pm p_\epsilon-\epsilon(Q(p_\epsilon)+b_0)+O(\epsilon^2),
       \qquad H_\epsilon(X_\pm)=O(\epsilon).
\]
In particular the \(a_\epsilon\) term contributes only at second order in this expansion for \(X_\pm\). By (6), the two terms in \(d_\epsilon\) cancel in the sum because \(\lambda_\epsilon(\widehat G)=s\). The terms in \(b_\epsilon\) after division by \(\epsilon^3\) are \(o(\epsilon)\). Oddness of \(h\) and evenness of its gradient now give
\[
 \epsilon^{-3}\bigl(f_\epsilon(\epsilon X_+)+f_\epsilon(\epsilon X_-)\bigr)
   =-2\epsilon\nabla h(p)\cdot(Q(p)+b_0)+o(\epsilon)>0
\]
by (4).

Take \(r\) small enough that the entire filled inner loop in the plane \(z=r\) lies in the inverse neighbourhood of (7) for all sufficiently small \(\epsilon\). Any zero there of \(Z_\epsilon\) would lie on (7) for small \(s\), hence have \(f_\epsilon>0\). But \(f_\epsilon\le0\) on this filled loop. Indeed the limit \(h\) is negative inside, with nonzero outward derivative on the boundary, and convergence for this fixed \(r\) is in \(C^1\). Thus \(Z_\epsilon\) extends over the disk without a zero, yielding winding zero, again a contradiction.

This proves the assertion about every two-plane with arbitrary real coefficients, including planes approaching a degenerate position at an arbitrary rate.

## 5. Admissibility and rational data

The preceding argument did not require the nominal kernel to cut out only its marks. Choose \(\epsilon\) sufficiently small and take a generic rational tuple inside the allowed perturbation ball. Such a tuple can be chosen to have its entire cubic base locus in affine real space equal to those fifteen points. For example apply the dense open interpolation statement of `../../equations/equations.tex`, lines 590–652, to sixteen points, with the sixteenth in any additional open ball. Delete the last point. The kernel grows and the deleted point is separated by independence, leaving just the first fifteen. These conditions also hold on an open set by fixing the extra point and retaining the two minors. On the neighbourhood \(N\) the full kernel now has no zero. Every choice of at most three cubics through the marks has a coefficient kernel containing a two-plane and so has an additional zero in \(N\). Four rational equations suffice by the projection argument at manuscript lines 215–246. Fit the bounded neighbourhood and the tuple into the given open simplex by a rational affine contraction. This proves the theorem.
