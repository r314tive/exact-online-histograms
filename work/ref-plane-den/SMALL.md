# The quintic endpoint is 9

For \((n,D)=(2,5)\), the lower check in REVIEW.md gives \(Q\ge9\). The following explicit construction attains 9. It extends the signed-edge test by using finite endpoint limits at retained nodes.

Take \(p(t)=\prod_{j=0}^4(t-j)\). In the ordinary five-by-five grid remove the following seven points with the indicated weights, and retain the other eighteen.
\[
\begin{array}{c|rrrrrrr}
(u,v)&(0,1)&(1,3)&(2,1)&(2,3)&(3,4)&(4,3)&(4,4)\\\hline
w&-3&4&3&3&-12&-7&12
\end{array}
\]
Every retained point has \(x+y\le6\), so \(((x+1)/9,(y+1)/9)\) puts these nodes strictly inside the standard simplex. Use the equations
\[
 p(x),\quad p(y),\quad H(x,y)=\sum_{u,v}w_{uv}\frac{p(x)}{x-u}\frac{p(y)}{y-v}.
\]
The weights annihilate the six rows \(1,u,v,u^2,uv,v^2\) on this list. The corresponding evaluation matrix has rank six (the first six columns have determinant −144). Hence the coefficient of every \(x^{4-i}y^{4-j}\) with \(i+j<3\) vanishes by polynomial division. This gives degree at most five. On the full grid the only nonzero values are \(w_{uv}p'(u)p'(v)\) at the removed points. The converse follows by multiplying any kernel member by a quadratic, reducing modulo \(p(x),p(y)\), and using the vanishing of the \(x^4y^4\) coefficient, as in equations.tex 848–860. Thus the equations are a basis and define exactly the eighteen points.

Write a direction as \((a,b,c)\). The vertical one is immediate at any removed node in the simplex. If \(|a|>0,\ |a|\ge|b|\), traverse \(1\le x\le2\) with \(y\) on the branch from 3 satisfying \(p(y)=(b/a)p(x)\). Both neighboring gap capacities at 3 are at least the central maximum, by reflection and the shift identity. Thus the continuous branch exists including ties and returns to 3. The values of \(H/p(x)\) at the open ends tend to opposite infinities because the two endpoint weights are positive. Every finite \(c/a\) is attained.

For \(|b|>0,\ |b|\ge|a|\), put \(r=a/b\) and traverse either \([1,2]\) or \([2,3]\) in \(y\), with \(p(x)=r p(y)\) on the branch from 2. At the outer ends \(H/p(y)\) tends to \(+\infty\) at 1 and \(-\infty\) at 3, since both weights are positive and \(p'(2)>0\). At the common retained endpoint \((2,2)\) the limit is zero. Indeed at any retained endpoint \((l,k)\) the limit is
\[
 p'(l)\sum_{v\ne k}\frac{w_{lv}}{k-v}
 +r p'(k)\sum_{u\ne l}\frac{w_{uk}}{l-u}.
\]
Consequently all nonzero \(c/b\) are covered. For zero use the same path over \([1,2]\) in \(y\) with the branch from \(x=4\). The two retained endpoint limits are \(-12-(9/2)r\) and \(24\), strictly opposite. Every open path point has the moving component nonzero. On the last branch \(3<x<5\) since \(p(5)=120\) exceeds the central maximum, and \(x+y<7\). The other paths satisfy the simplex inequalities as well. This proves \(Q_{\min}(2,5)=9\).

# The quartic endpoint is 8

For \((n,D)=(2,4)\), the lower check in REVIEW.md gives \(Q\ge8\). Here is an explicit construction attaining 8. The only finite numerical certificate is positivity of sixteen univariate polynomials on the unit interval. The verification uses exact rational arithmetic.

Take the following twelve points, charted by \(((x+1)/8,(y+1)/8)\).
\[
 (0,2),(0,5),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,1),(4,0),(4,1).
\]
They are strictly interior. Write
\[
 (L_1,L_2,L_3)=(x-2,y-1,x+y-4),\qquad
 q(a,b,c)=a x(x-1)+b xy+c[(y-2)(y-5)-10x].
\]
Use
\[
 (Q_1,Q_2,Q_3)=(q(5,2,1),q(1,6,1),q(5,8,2)),\qquad
 F_i=L_jL_kQ_i\quad(\{i,j,k\}=\{1,2,3\}).
\]
On \(L_i=0\) only \(F_i\) remains. The respective restrictions of \(Q_i\) are \(y(y-3),(x-1)(x-4),-(x-1)(x-4)\). Each line consequently contains exactly the four indicated zeros, including both intersections with the other lines. Off the lines the three independent coefficient triples reduce the zero condition to \(x(x-1)=xy=(y-2)(y-5)-10x=0\), giving the three further points \((0,2),(0,5),(1,0)\). Every quartic vanishing on the twelve points restricts to a scalar multiple of \(F_i\) on each line. Subtract the three corresponding multiples. The remainder is divisible by \(L_1L_2L_3\), with affine quotient vanishing at three noncollinear points off those lines. This proves that \(F\) is the entire degree-four kernel basis and that its common zero set is exactly the twelve points.

Put \(P=(19/8,11/8)\), \(R=1/2\), and let
\[
 B=[F_x(P),F_y(P),F(P)],\qquad (g_1,g_2,h)^\top=B^{-1}F.
\]
Here \(\det B=-800415/4194304\). Thus at the center \(g=0,\ h=1\) and the derivative of \(g\) is identity. The closed disk of radius R about P lies strictly inside the chart. The certificate below gives
\[
 h(P+R e)<0,\qquad e\cdot g(P+r e)>0
 \quad (\|e\|=1,\ 0<r\le R).
\]
This suffices for every direction. For \((a,b)\in\mathbb R^2\times\mathbb R\) with \(b\ne0\), the vector field \(g-(a/b)\max(h,0)\) points strictly outward along the circle. It has a zero in the interior by Brouwer, applied to the disk projection of identity minus the field. At any such zero \(h>0\), since otherwise \(g=0\) forces the center, where \(h=1\). Hence the direction is realized off the common zeros. The compact disk avoids the origin in value space so its projective image is closed. This includes \(b=0\). Invertibility of B proves the result for F.

To verify the signs, expand
\[
 \frac{e\cdot g(P+r e)}r
       = 1+A\rho+B_2\rho^2+C\rho^3,\qquad \rho=r/R.
\]
Use \(e=((1-t^2)/(1+t^2),2t/(1+t^2))\) and its three quarter-turns, \(0\le t\le1\). Multiply each of
\[
    -h(P+Re),\quad 1+A/3,\quad 1+(2A+B_2)/3,\quad 1+A+B_2+C
\]
by \((1+t^2)^5\). These are polynomials of degree at most ten. The last three expressions, before multiplication, are the nonconstant-index Bernstein coefficients in \(\rho\). On each interval \([j/4,(j+1)/4]\) the **degree-ten** Bernstein coefficients in \(t\) of all sixteen polynomials are strictly positive. In the order of the four expressions, taking the minimum over the four arcs, the four subintervals and the eleven coefficients gives
\[
 \frac{714795593}{5449973760},\qquad
 \frac{1857075481}{2607897600},\qquad
 \frac{1162429507}{3477196800},\qquad
 \frac{3227717}{154828800}.
\]
For reproduction run \(\texttt{nice -n 15 python3 -IBS verify\_quartic.py}\) from this directory. The script recovers the angle polynomials by exact interpolation at 0 through 10. For power coefficients \(a_i\) after reparametrizing a subinterval to \([0,1]\), its Bernstein coefficient of index \(k\) is \(\sum_{i\le k}a_i\binom ki/\binom{10}i\). The script also checks the quintic determinant, moment and endpoint calculations. Output is in verify_quartic.log. No numerical root-finding is needed for either construction.

# Degrees 6 and 8

For completeness the previously known upper argument in ../ref-denom/CYCLIC.md §§1–2 specializes as follows. On the grid \(0\le x,y\le D-1\) of integers take the zero set of
\[
 H=(D-1)\binom{x+y-1}D-\binom{x}{D-2}\binom y2-\binom y{D-2}\binom x2.
\]
Use falling-factorial binomial polynomials. Together with the ordinary degree-D univariate grid polynomials in the two coordinates, H cuts out precisely this finite list. verify_quartic.py checks the full-grid list, the count, the chart \(((x+1)/(D+4),(y+1)/(D+4))\) and the exact rank for both degrees, independently of the general argument. One has \(H(D-2,2)=-1\) and \(H(D-2,3)=D-4>0\). For a nonvertical direction take the larger coordinate among the two univariate components. Traverse its gap \([2,3]\) with the other on the inverse branch from \(D-2\), as in the quintic proof. The outer and penultimate gaps have at least the required capacity by reflection and the shift identity. Thus the endpoints give opposite signs of H, and division by the moving polynomial, nonzero in the open gap, realizes every finite last ratio. The sum of the two coordinates stays strictly below \(3+(D-1)=D+2\). The vertical direction is realized at the origin. This proves the claimed upper bounds.
