# A reflected Boolean chart gives Q=n+5 for every n≥5

Use the Boolean kernel from TeX 1112–1192, with the original \(x,y\) for computations. For the chart only, reflect bits 1, 3 and 4, i.e. \(u_i'=1-u_i\) for those three and \(u_i'=u_i\) otherwise. This is bitwise xor with 22 on the first five coordinates. Take \(q_i=(u'_i+1)/(n+5)\), plus the final coordinate by subtraction. In the three rows of TeX 1138–1140 the maximum number of reflected ones in the first five bits is respectively \(4,3,1\). Adding the corresponding number \(0,1,2\) of extra ones gives total at most four. The vertical direction occurs at vertex 22, with all extras zero.

Use the same joined paths for a largest direction coordinate, but take signed edges
\[
  (6,22),\quad (5,13),\quad (19,23),\quad(24,26),\quad(22,23)
\]
for the first five axes, and the same vertex 22 for a moving extra. Their endpoint signs are respectively \((-,+),(-,+),(+,-),(-,+),(+,-)\). Put \(R=\sqrt2\), let \(a,b,c,d,e\in[0,R]\) denote the five radicals \(\sqrt{1+4t a_i}\) in order, and write \(\beta\) for the final direction component. Denote by \(S\) the sum of all *lower* extra roots, even if an extra is moving. Let \(h_j\) be the value on the path from index j with extras lower. Each reflected coordinate remains above −1.

The two auxiliary paths 6 and 22 have reflected first-five sum at most \(5/2+R/2\), since after reflection they have only one or zero high roots. If \(S\) first reaches \(4/3\), then up to that time these paths have total less than 5. Their initial signs are \(-,+\), and at the hit
\[
 2(h_{22}-h_6)=a(1+b+2d-4S)\le0
\]
since \(1+3R<16/3\). One of them therefore solves \(h=t\beta\) at a nonzero parameter, including a tie where a vanishes. Otherwise they stay in the chart throughout. Unless one of them already gives a solution, we have
\[
 h_6<t\beta<h_{22},\qquad 4S<1+b+2d.                 \tag{1}
\]

At vertex j the reflected first-five sum is \(5/2+W_j/2\), where \(W_j\) is the signed sum of the five radicals with plus signs at the ones of \(j\operatorname{xor}22\). For the moving coordinate its radical is at most 1 and no greater than any other radical. For axes 1 and 5, \(W_j\le R\) on both chosen paths. For axis 3 the larger value is \(W_{19}=-a-b+c-d+e\le R\) since \(c\le b\). For axis 4 the larger value is \(W_{24}=-a+b+c+d-e\), and by (1)
\[
 W_{24}+2S<1/2+3b/2+c+2d-a-e\le1/2+5R/2<5
\]
because \(d\le a,e\). For a moving extra, \(W_{22}\le0\) and replacing the lower root by the upper one increases the sum by at most 1, so \(5/2+4/3+1<5\) suffices.

Only axis 2 remains. The larger value is \(W_{13}=a+b-c+d+e\). Suppose the total first reaches 5 on this path. Up to that time vertex 5 is also in the chart, so we may assume \(h_5<t\beta<h_{22}\). Write \(v=\sqrt{2-b^2}\), \(z=a+d\). Since the second direction coordinate is maximal in modulus, \(0\le b\le1\) and \(b\le a,c,d,e\le v\). We have \(2S=5-z-e+c-b\), whence (1) gives
\[
 2z>9-4v-b>3,\qquad z\le2v
\]
using \(4v+b\le\sqrt{34}<6\). Direct subtraction now gives
\[
\begin{aligned}
 0&<2(h_{22}-h_5)\\
  &=(a+e)(1+b)+c(e-d)-4zS\\
  &\le (a+e)(1+b)+b(e-d)-2z(5-z-e)\\
  &\le 2v+b(4v-z)-2z(5-z-v).
\end{aligned}
\]
The first estimate uses \(e-d-2z<0\) and \(c\ge b\). The last expression is convex in z. At \(z=3/2\) it equals \(5v+b(4v-3/2)-21/2<0\), since \(v<3/2\) and \(bv\le1\). At \(z=2v\) it equals \(2v(6v+b-9)<0\) by \(6v+b\le\sqrt{74}\). This contradiction settles axis 2.

Thus all necessary paths stay inside the simplex and meet the requested line by the same intermediate-value argument. Together with LOWER-2.md this gives
\[
                         n+4\le Q_{\min}(n,2)\le n+5 \quad(n\ge5).
\]
The earlier BOOLEAN-6.md uses no reflection but is superseded by this estimate.
