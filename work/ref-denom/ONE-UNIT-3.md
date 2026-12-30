# Cubics in every dimension n ≥ 3 with Q=n+5

Use the cubic row of CYCLIC.md with the cycle of indices **restricted to the first three coordinates**. Exchange only the three corresponding nodes. Its grid argument remains valid in every \(n\ge3\), since the cyclic sum over these three indices remains at most S on the whole grid. Thus
\[
  g(x)=x(x-1)(x-2),\qquad h=f(S)-\frac12 E(x),\qquad
  f(S)=\binom{S-1}3,\quad E(x)=\sum_{i=1}^{3}\binom{x_i}2 x_{i+1}
\]
with cyclic subscripts only in E. Nodes have sum at most 4. We need \(x_l>-1,\ S<5\) for the witnesses.

Choose the pivot k of maximum \(|a_k|\) for a nonvertical direction \((a,b)\). Choose consecutive indices i,j in the three-cycle avoiding k. The negative path P starts at \(x_i=2,x_j=1\), all other coordinates 0. The positive path T starts at the same vertex with \(x_k=1\) added. On the grid their h values are \(-1/2,1/2\), respectively. Use \(g(x_l)=ta_l\) along the inverse branches, up to \(t_*=2/(3\sqrt3\,a_k)\), where the two paths join. All branches exist also on the opposite interval.

## A symmetric bound on the negative path

At \(|t|\le |t_*|\), the three roots at any index can be written
\[
  L=v+w,\quad M=1-2w,\quad U=2-v+w,\qquad
  2w(1-4w^2)=ta_l,\qquad v=1-\sqrt{1-3w^2}.
\]
This follows by solving for the other two roots given M. Here \(w\) is odd in t, \(|w|\le p=1/(2\sqrt3)\), and \(0\le v\le 1-\sqrt3/2<1/7\) is even. Each coordinate stays above −1.

If \(S(P)\) first reaches \(9/2\) by increasing absolute parameter, consider that time and its opposite. Their sums add to at least \(6-2v_i\), since only the branch U at i contributes a negative even displacement. The opposite sum is therefore above 1. As \(f(9/2)=35/16\) and \(f(S)\ge-1/(9\sqrt3)>-1/10\) for \(S\ge1\), the two f values add to more than two.

The average of E on these same two paths is less than \(3/2\). Write l for the third index in the cycle. The three averages, in order from i, are
\[
 \frac{(2-v_i)(1-v_i)+w_i^2}2-(3-2v_i)w_iw_j\le5/4,
\]
\[
 2w_j^2v_l-w_jw_l\le 1/42+1/12,\qquad
 \frac{(v_l^2-v_l+w_l^2)(2-v_i)+(2v_l-1)w_lw_i}2\le1/24.
\]
Use \(3w_l^2=2v_l-v_l^2\) and \(|w|\le p\). Thus the two values of \(h-tb\) sum to a positive number. Starting at the negative value at zero, one interval gives the required solution inside the chart.

## The positive path fits too

Otherwise \(S(P)<9/2\) throughout the symmetric interval. Suppose \(S(T)\ge5\) somewhere between zero and \(t_*\), say \(t=\lambda t_*\) with \(0<\lambda\le1\). The extra increment \(M_k-L_k=1-v_k-3w_k\) must exceed \(1/2\), so \(0<w_k<1/6\) and \(\lambda<4\sqrt3/9\) by the displayed cubic formula.

Write \(Z(t)\) for the sum of all lower branches outside \(i,j,k\). It is convex with \(Z(0)=0\), by the root-zero inverse argument of CYCLIC.md. The positive path has total
\[
 S(T)=4+Z(t)-v_i+w_i-2w_j-2w_k.
\]
Denote values at \(t_*\) by stars. The cubic identity gives
\[
 \left|w_l^*-\frac{w_l(t)}{\lambda}\right|
 = |w_l^*|\frac{4((w_l^*)^2-w_l(t)^2)}{1-4w_l(t)^2}
 \le4p^3=\frac1{6\sqrt3}.
\]
Consequently \(Z(t_*)\ge Z(t)/\lambda\) and \(S(T(t))\ge5\) imply
\[
 S(T(t_*))\ge4+\lambda^{-1}-\frac17-\frac5{6\sqrt3}>9/2 .
\]
This contradicts \(T(t_*)=P(t_*)\). Thus both required paths stay in \(S<5\). The original opposite endpoint signs finish the proof, with the origin giving a vertical value.
