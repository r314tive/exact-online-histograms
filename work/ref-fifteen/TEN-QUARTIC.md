# Ten marks on a smooth elliptic quartic

**Lemma.** On a smooth real elliptic curve \(C\subset\mathbb P^3\) embedded by a complete degree-four line bundle \(H=\mathcal O_C(1)\), any ten distinct real points \(S\) are exactly the real projective common zero set of three real homogeneous equations of degrees at most three. Mixed degrees suffice on every affine chart.

## Setup

Write \(Z=\sum_{s\in S}s\), \(M=H^3(-Z)\), and \(N=HM^{-1}\), both of degree two. Each has a real base-point-free pencil of sections. We use the genus-one real divisor fact in [TEN-SMOOTH.md](TEN-SMOOTH.md). The curve is a complete intersection of two quadrics. Indeed Riemann–Roch gives at least two independent quadrics through it. They have no common component by irreducibility and nondegeneracy of the curve. Their intersection has degree four and is a complete intersection, so the irreducible degree-four curve exhausts it with multiplicity one and no embedded points. The resulting ideal gives surjective restriction of spatial cubics since the two quadrics times linear forms have dimension eight and \(h^0(H^3)=12\). For any independent pair of quadrics through \(C\), their differentials are independent along \(C\).

If \(M\) is in the identity component of \(\operatorname{Pic}^2(C)(\mathbb R)\) with respect to a real origin, it has a section with no real zeros. The two quadrics and one lifted cubic whose restriction equals this section times the canonical section of \(Z\) solve the problem. Hence assume that there are two real components and \(M\) lies in the other class. Each real divisor in \(|M|\) then consists of one real point on each component.

Choose a basis \(m_0,m_1\) of \(H^0(M)\) and cubic lifts \(F_0,F_1\) of \(\sigma_Z m_0,\sigma_Z m_1\), where \(\sigma_Z\) is the canonical section vanishing simply at the ten marks.

## A pencil of planes with controlled axis

We construct linear forms \(L_0,L_1\) and a quadric \(Q\) through \(C\) with the following properties.

1. Their common line \(D=\{L_0=L_1=0\}\) misses \(Q(\mathbb R)\).
2. On \(C\), the section \(\gamma=L_0m_1-L_1m_0\) of \(HM\) has only simple real zeros, all marked.

Take a basis \(n,n'\) of \(H^0(N)\) to be specified, and denote by \(X_{ij}\) the unique linear forms on the ambient space giving \(n_i m_j\), with \(n_0=n,n_1=n'\). The quadric
\[
                    Q_0=X_{00}X_{11}-X_{01}X_{10}
\]
is nonzero and vanishes on \(C\). If \(M\ne N\) the four products form a basis, since the base-point-free pencil sequence shows the kernel is \(H^0(N M^{-1})=0\). If \(M=N\), a basis change gives the usual three independent products and their conic relation. In either case the line \(D_0=\{X_{00}=X_{01}=0\}\) lies on \(Q_0\), and meets \(C\) scheme-theoretically in the zero divisor of \(n\) because \(m_0,m_1\) generate their bundle. Any complementary quadric \(Q_1\) in the pencil restricts to that nonzero binary quadratic on \(D_0\), up to a nonzero scalar.

For any desired \(\gamma\in H^0(HM)\) there are linear forms \(A_0,A_1\) with \(\gamma=A_0m_1-A_1m_0\). This follows by the same pencil sequence because \(H^1(HM^{-1})=H^1(N)=0\). Set
\[
                L_i=X_{0i}+\rho A_i \qquad(i=0,1).
\]
The section is now \(\rho\gamma\). Scaling by \(\rho\ne0\) does not affect its divisor.

If \(N\) is in the identity class, take \(n\) with no real zeros. Then \(Q_1|_{D_0}\) is definite, and \(Q=Q_1\) still misses the nearby line \(D\) for small nonzero \(\rho\). Also \(HM=NM^2\) is in the identity class in degree six, so choose \(\gamma\) with no real roots.

If \(N\) lies in the other class, then \(H=NM\) is in the identity class. Since \(M=H^3(-Z)\) is in the other class, \(S\) contains an odd number of points on each real component. Choose one mark \(u\) on either component and one mark \(v\) on the other with \(\mathcal O(u+v)\ne N\), possible since there are ten marks. Take \(\gamma\) with simple real zeros exactly \(u,v\) and four nonreal zeros, possible because \(HM=NM^2\).

The following sign choice arranges that some quadric through \(C\) misses \(D\). Start with \(n\) vanishing at \(u\), its other root necessarily different from \(v\). Hold \(n'\) independent and vary \(n\) a little in its pencil. Its two real zeros \(x,y\) stay simple, one in each component, and \(x\) moves through \(u\) with nonzero speed by the implicit function theorem and \(n'(u)\ne0\). As a quadratic form in projective coordinates put
\[
                         P=-A_0X_{11}+A_1X_{10}.
\]
At \(x,y\) this is \(-n'\gamma\). The values have an intrinsic sign since the degree is even. At the initial parameter the value at \(x\) has a simple zero and that at \(y\) is nonzero. Vary to the side where both values have the same strict sign. Fix this \(n\). On \(D_0\), \(Q_1\) vanishes simply at \(x,y\). In a binary coordinate basis using these two points, its only term is the nonzero mixed term. Thus for some real \(c\), \((P+cQ_1)|_{D_0}\) is definite by cancelling the mixed term. On the moved line \(D\) we have exactly
\[
              (Q_0+\rho cQ_1)|_D=\rho(P+cQ_1)|_D.
\]
Definiteness persists there for sufficiently small nonzero \(\rho\). Hence \(Q=Q_0+\rho cQ_1\) works, including the case \(M=N\). This proves both properties, taking \(\rho\gamma\) as the final section.

## Elimination and local multiplicities

Choose a complementary quadric \(R\) to \(Q\) in the pencil. On the compact real projective surface \(Q=0\) use the two equations
\[
                  L_i R+\epsilon F_i=0 \qquad(i=0,1).
\]
For nonzero \(\epsilon\) a solution must also satisfy \(\Delta=L_0F_1-L_1F_0=0\). Its restriction to \(C\) is \(\rho\sigma_Z\gamma\). In particular the real zeros on \(C\) are the ten marks, simple except for double zeros at \(u,v\) when those occur.

Before taking \(\epsilon\) small, change \(F_i\) by \(R\) times arbitrary linear forms to make \(d\Delta\) vanish on the tangent plane of \(Q\) at each double zero. Indeed the derivative along \(C\) already vanishes. The change in the remaining derivative is \((L_0f_1-L_1f_0)dR\) on \(Q\) at that point. The coefficient can be prescribed independently at the two points by linear interpolation since the \(L_i\) never vanish together there. This does not change the restrictions on \(C\).

Any additional real solutions for a sequence \(\epsilon\to0\) would have a projective limit on \(Q=R=0\), since the common line of \(L_i\) misses the real surface. They must therefore limit to a mark by the equation \(\Delta=0\). Near that mark pick an \(i\) with \(L_i\ne0\). The equation \(L_i R+\epsilon F_i=0\) on the smooth surface \(Q=0\) gives a smooth local graph over the original curve, by transversality. It goes through the mark for all \(\epsilon\). Restricted to this graph, \(\Delta\) has a simple zero persisting uniquely at a simple mark. At a double mark the restricted function and its first derivative vanish there for every \(\epsilon\) by the derivative correction. Its second derivative stays nonzero on a fixed neighbourhood by continuity from \(\epsilon=0\), so there is no other root. This excludes every additional limit. The quadric and two cubics have exactly the desired real projective zeros. In the first easy case there were two quadrics and one cubic. Both patterns have the required affine degree bound.
