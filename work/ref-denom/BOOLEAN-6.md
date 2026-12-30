# The same Boolean example gives Q=n+6 for n≥5

Use the original coordinates and definitions of BOOLEAN-DENOM.md and the same unaltered sum \(S=S_0(t)\) of the lower extra roots. Change just the fourth of the five signed edges in TeX 1174 to \((24,26)\), which also has signs \((-1,1)\). The only initial vertex with more than three ones among those edges is now 23. Let
\[
 R=\sqrt2,\qquad (a,b,c,d,e)=(\sqrt{1+4t a_i})_{i=1}^5,
 \qquad z=a+c.
\]
These five radicals lie in \([0,R]\). Write \(\beta\) for the last direction coordinate and \(h_j\) for the value on the path from Boolean index j with all extras lower.

Until the first hit of \(S=4/3\), every path from a vertex with at most three ones and with all extras lower has coordinate sum at most \(5/2+3R/2+4/3<6\). The first-hit argument in BOOLEAN-DENOM.md 9–13 therefore already works with budget 6. If there is no hit and none of these shorter paths solves the problem, then throughout the segment
\[
 h_3<t\beta<\min(h_{19},h_{22}).
\]
Direct subtraction gives
\[
 2(h_{19}-h_3)=a(1+2d+b-4S),\quad
 2(h_{22}-h_3)=a(1+2d+b)-(c-e)(1+d+b)-4zS.
\]
In particular \(4S<1+2d+b\). Write \(T=5/2+(z+d-b-e)/2\) for the first-five sum at vertex 22. At vertex 23 this sum is \(T+e\). At vertex 22 with a moving extra the total increases by at most 1, just as in the draft.

We claim \(T+S+1<6\) and \(T+S+e<6\). Otherwise one of the following contradictions holds.

* If \(T+S+1\ge6\), then \(z>9/2-2R>R\) by the bound on \(4S\). Substituting \(S\ge5-T\) into the second difference gives
\[
 0>z(11-2z-d+3b+2e)-a(2+3d+2b)-e(1+d+b)
   \ge z(11-2z-R)-R(2+3R)>0.
\]
For the middle bound, the coefficient of b is \(3z-2a-e>0\). After putting \(b=0\), the minimizing choices are \(d=R,e=0,a=R\). The final concave quadratic is positive at \(z=R,2R\), with values \(R(9-6R),R(20-13R)\).

* If \(T+S+e\ge6\), then \(z>13/2-3R>2\). Substituting \(S\ge6-T-e\) gives
\[
 0>z(15-2z-d+3b-2e)-a(2+3d+2b)-e(1+d+b)
  \ge z(15-2z-3R)-R(3+4R)>0.
\]
The same b estimate applies. Now minimize with \(d=e=a=R\). At \(z=2,2R\) the last concave quadratic has values \(14-9R,27R-36\), both positive.

Thus every required path stays in the chart \(q_i=(u_i+1)/(n+6)\), including all ties. The original signed edges finish the argument. Nodes have weight at most five, so this is the smallest integer denominator for this particular unreflected translation by one. This does not claim optimality among all configurations.
