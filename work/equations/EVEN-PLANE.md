# Even degrees in the plane can also attain the counting bound

**Theorem.** For all sufficiently large even D, \(Q_{\min}(2,D)=D+3\), where the prescribed number of nodes is \(N=\binom{D+2}2-3\). This differs from dimensions at least three. In dimension two the omitted vertices can be *mixed*, avoiding the even-degree obstruction for pure omissions.

Write \(d=D-1\), which is odd, \(p(X)=\prod_{k=0}^{d-1}(X-k)/(d-1)!\), \(C_k=\binom{d-1}k\). Then \(p'(k)=(-1)^k/C_k\). Use three barycentric coordinates with \(x+y+z=D,\ q_i=(x_i+1)/(D+3)\). In the nonnegative integer triangle omit precisely the three cyclic rotations of \((D-1,1,0)\). The kernel in degree D has basis
\[
             F_1=p(x)y,\quad F_2=p(y)z,\quad F_3=p(z)x.
\]
Indeed these are the omitted cardinal functions up to a common factor. The entire common affine zero set consists of the retained points. If \(xyz\ne0\), all three are integer roots of p. If \(x=0\), either \(z=0\) or \(y\in\{0,\ldots,D-2\}\), giving exactly the retained points there, and similarly by rotation. The simplicity of all nodes is not required. The argument below proves a statement on real simplex sets.

Take any projective direction. We seek a point with \(x,y,z>-1\) whose image realizes the direction off the common zeros.

## Two components are comparable

First suppose the second largest absolute component is at least \(D^{-20}\) times the largest. Reorder cyclically so that the two largest are the first two, in either order. The requested ratios are \(F_2/F_1=r\), \(F_3/F_1=w\), with \(D^{-20}\le |r|\le D^{20},\ |w|\le1\).

Use \(u\in[0.4,0.6]\), \(\lambda=1/(1+\exp u)\), and a signed integer h of parity specified by \((-1)^{h+1}=\operatorname{sign}(r)\). We claim these choices can be made so that, writing
\[
        L=-\log|r|,\qquad W_h(u)=hu-\log(e^u-1),
\]
we have for some absolute \(\epsilon>0\)
\[
                 W_{h-2}(u)+\epsilon<L<W_h(u)-\epsilon.          \tag{1}
\]
Indeed for fixed u the closed intervals for the chosen parity tile the line. On this u interval a fixed L meets only finitely many endpoints as u varies, since only finitely many h are relevant and each \(W_h\) is strictly convex. Thus one can avoid them. The strict margins can be made uniform for bounded L by compactness, treating the two parities separately. For all sufficiently large \(|L|\), choose h of the specified parity so that \(W_{h-1}(1/2)\) is within \(1/2\) of L. The derivative of \(W_{h-1}\) has constant sign and arbitrarily large modulus throughout \([0.4,0.6]\), so one can achieve \(W_{h-1}(u)=L\), giving margin at least 0.4. This proves (1), with \(h=O(1+\log D)\).

Take \(i=\lfloor\lambda D\rfloor,\ j=i+h,\ s=D-i-j\). Both i and j are between \(0.35D\) and \(0.41D\), while \(0.18D<s<0.30D\), for large D. Thus \(C_s/C_i\) is exponentially small, uniformly by the ratios of consecutive binomials. Moreover
\[
 \log\frac{C_i s}{C_j j}=-W_h(u)+o(1),\qquad
 \log\frac{C_{i+1}s}{C_{j-1}(j-1)}=-W_{h-2}(u)+o(1) ,
\]
since \(C_{k+1}/C_k=(D-2-k)/(k+1)\), and \(s/j\) tends uniformly to \(e^u-1\). The accumulated error is \(O((1+|h|)^2/D)\).

For \(i\le x\le i+1\), solve \(F_3/F_1=w\) in its undivided form by taking \(y=D-x-z\) and
\[
                       p(z)=w\,p(x)(D-x-z)/x .
\]
There is a continuous solution with \(z=s+O(e^{-cD})\) for an absolute \(c>0\). More precisely \(z-s=O(C_s |p(x)|)\). To see this, on \([i,i+1]\) the absolute value of p is at most \(D^{O(1)}/C_i\) by factoring out the simple root i and bounding the remaining correction by a harmonic product. On the interval \(|z-s|\le D^{-2}\) its derivative in z is \(((-1)^s/C_s)(1+o(1))\) by the same product estimate and differentiation. The varying right side and its derivative are \(O(|p(x)|)\), so strict monotonicity and the endpoint inequalities yield a unique solution there. It equals s at both endpoints.

Along the open interval the ratio \(F_2/F_1\) is continuous and has endpoint limits
\[
 (-1)^{h+1}\frac{C_i s}{C_j j}(1+o(1)),\qquad
 (-1)^{h+1}\frac{C_{i+1}s}{C_{j-1}(j-1)}(1+o(1)).
\]
Indeed the derivative of z at either endpoint is exponentially small, by the bound on \(z-s\) and the simple roots at \(i,i+1\), so the derivative of y there is \(-1+o(1)\). By (1) these limits bracket r strictly, and all coordinates are positive. An interior point gives the required ratios.

## One component dominates

Now rotate so \(F_1\) is requested as the largest component, with ratios \(r,w\), \(\mu=\max(|r|,|w|)<D^{-20}\). The case \(\mu=0\) is immediate at \((D-1,1,0)\). For positive \(\mu\), start at one of the boundary triples
\[
              x=-1,\qquad y=b,\qquad z=k=D+1-b,
              \qquad b\in\{3,4,5,6\}.
\]
Then \(p(x)=-d\), both b and k are roots, and \(C_k=C_{b-3}\). We will move strictly inside. With \(y=b+v,\ z=k+t,\ x=-1-v-t\), the equations for v and t are
\[
 p(b+v)=r\,p(x)y/z,\qquad p(k+t)=w\,p(x)y/x .
\]
Uniformly in b, they have a solution with the following estimates, in which a zero target gives zero displacement:
\[
 v=-(-1)^b db\,C_b(r/k)(1+o(1)),\qquad
 t=-(-1)^b db\,C_{b-3} w(1+o(1)).
\]
Indeed on the box \(|v|,|t|\le D^{-10}\), \(p(x)=-d(1+O(D^{-10}\log D))\) and the other factors in each right side differ from their initial nonzero values by relative \(o(1)\). The inverse branches at b and k have slopes of modulus \(O(D^6)\) on the required range, by the factored-root estimate already used. Applying these inverses gives a continuous self-map of the box since \(D^6 O(D\mu)=o(D^{-10})\). Brouwer gives a fixed point, and the same uniform estimates prove the displayed formulas. The sign for t uses \((-1)^k=-(-1)^b\).

Finally
\[
 \frac{C_b}{k C_{b-3}D^2}\longrightarrow
               \frac1{b(b-1)(b-2)}=:A_b .
\]
For \(\max(|R|,|W|)=1\) at least one of the four expressions
\((-1)^b(A_b R+W)\) is strictly positive. Otherwise the signs required of the monotone sequence \(A_b R+W\) would alternate weakly and force it to vanish at two different indices, impossible. The maximum is therefore bounded below by a positive constant on this compact set. Use \(R=D^2r/\max(D^2|r|,|w|)\) and \(W=w/\max(D^2|r|,|w|)\). The displacement estimates now give \(-v-t>0\) for a suitable b. Hence \(x>-1\) and the other two coordinates stay positive. This covers the remaining directions and proves equality with the counting lower bound.
