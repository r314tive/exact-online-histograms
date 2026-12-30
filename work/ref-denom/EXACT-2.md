# Exact common denominator for quadrics, n ≥ 5

For \(n\ge5\), **\(Q_{\min}(n,2)=n+4\)**, for the standard simplex and exactly \(N=n(n+1)/2\) interior points. The lower bound is in LOWER-2.md. Here is a different, simpler example giving the matching bound. It also gives the qualitative quadratic obstruction with no tables of Boolean determinants or long expressions.

## Nodes and kernel

Use ordinary coordinates \(u_1,\ldots,u_n\), put \(S=\sum_i u_i\), and take the graph of a five-cycle on the first five indices with every remaining index isolated. Write \(E\) for the five edges. Set
\[
  g_i=u_i(u_i-1),\qquad h=(S-1)(S-2)-\sum_{ij\in E} u_i u_j .
\]
On a Boolean vertex of weight \(w\), the subtracted sum is the number of induced edges. The zeros are exactly the singletons, the nonedge pairs, and the five triples of consecutive cycle vertices. In fact at weight three exactly two induced edges are needed, and from weight four on the first term is at least six. There are \(n+\binom n2-5+5=N\) points.

Modulo the \(g_i\), any quadric vanishing at them is multilinear. If its constant is \(\lambda\), the singleton coefficients are \(-\lambda\) and all nonedge pair coefficients are \(\lambda\). If the cyclic edge coefficients are \(c_1,\ldots,c_5\), the triples give \(c_i+c_{i+1}=\lambda\) for each i modulo five. Thus all \(c_i=\lambda/2\). This is exactly \(\lambda h/2\) modulo the coordinate equations. The kernel consists of the \(n+1\) indicated independent functions. All joint zeros are simple and no complex projective zeros occur at infinity, by the coordinate equations.

Use \(Q=n+4,\ q_i=(u_i+1)/Q\), with the last barycentric coordinate determined by subtraction. Every node has \(1\le S\le3\), so all nodes are strictly interior. We will realize all lines in \(u_i>-1,\ S<4\).

## A bound for the sum along the paths

For a nonvertical direction \((a,\beta)\) choose a largest \(|a_k|\) and put \(t_*=-1/(4a_k)\). Take an edge \(ij\) of the cycle such that k is distinct from and adjacent to neither endpoint. For k on the cycle use its two nonneighbors, and for k isolated use any cycle edge. Write \(i',j'\) for the respective other neighbors of \(i,j\) on the cycle.

For t between 0 and \(t_*\), put
\[
 r_l=\sqrt{1+4ta_l},\quad l_l=(1-r_l)/2,\quad r=r_k,\quad d=r_i+r_j .
\]
Here \(0\le r\le1\) and \(r\le r_l\le\sqrt{2-r^2}\) for all l. Use three paths. The path O takes all lower roots \(l_l\). The path P adds the two increments \(r_i,r_j\) on the two edge coordinates. The path T adds the further increment \(r_k\) on k. All coordinates stay above −1 and \(g=ta\) everywhere. At \(t=0\) the values of h on O, P, T are \(2,-1,1\), respectively. The last two paths meet at \(t_*\).

Put \(Y=S(O)\). The key cancellation is
\[
 h(P)-h(O)
   =d(2Y+d-4)+\tfrac12(r_i r_{i'}+r_j r_{j'}).                 \tag{1}
\]
Indeed the edge sum increases by
\(r_i(l_{i'}+l_j)+r_j(l_i+l_{j'})+r_i r_j
=d-\tfrac12(r_i r_{i'}+r_j r_{j'})\).

If \(S(P)=Y+d\) first reaches \(7/2\), then both O and P remain in the chart up to that time and the right side of (1) is nonnegative, since it is \(d(3-d)\) plus a nonnegative term and \(d\le2\sqrt2<3\). The initial strict ordering of \(h(P)-t\beta\) and \(h(O)-t\beta\) around zero cannot persist, giving the required solution at a nonzero parameter.

Otherwise O and P stay in the chart, and unless already done we have \(h(P)<t\beta<h(O)\) throughout. In particular \(d>0\). By (1) and the minimum radical bound,
\[
 Y < 2-\frac d2-\frac r4,\qquad
 S(T)=Y+d+r<2+\frac d2+\frac{3r}4
 \le 2+\sqrt{2-r^2}+\frac{3r}4
 \le 2+\frac{5\sqrt2}{4}<4 .
\]
The last comparison uses Cauchy. Thus T is also in the chart. The function \(h(T)-t\beta\) starts positive and ends negative since \(T(t_*)=P(t_*)\). Its zero occurs at \(t\ne0\). Every step allows tied largest coordinates, even multiple zero radicals. The vertical line is met at O at \(t=0\).

The line criterion at TeX 206–221 now gives \(e_{\mathcal P_2}=n+1\). Together with LOWER-2.md this establishes exact optimality in the stated class. The argument does not address minimal point count or stability.
