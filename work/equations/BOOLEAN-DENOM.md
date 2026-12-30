# Quadrics. One-sided length and asymptotically best denominator

Use the Boolean example from the paper for \(n\ge5\), with \(g_i=u_i(u_i-1)\) and \(h=H(x)+(3-2x_1-2x_3-2x_4)S\), \(S=\sum y_j\). Then \(Q=n+7\) suffices for the standard simplex by \(q_i=(u_i+1)/Q\), with the last barycentric coordinate determined by subtraction. This sharpens the \(4n+1\) argument in DENOMINATOR.md. Since counting requires \(Q\ge n+3\), the best leading constant is one.

All prescribed nodes have weight at most five, by the three rows in the paper. A nonzero vertical value occurs at vertex 3 in the first five variables with all other coordinates zero. It remains to realize every nonvertical \((a,b)\) at a point with all coordinates above \(-1\) and with sum less than 7.

Use the joined paths in the paper for a largest coordinate of \(a\), with parameter from \(0\) to \(t_*=-1/(4a_i)\). Always let \(S_0(t)\) denote the sum of the **lower** roots in the extra variables, even when the path itself switches to one upper root. Every coordinate lies in \([(1-\sqrt2)/2,(1+\sqrt2)/2]\). A lower root is at most \(1/2\), and a moving upper root on the chosen axis is at most 1.

If \(S_0\) reaches \(4/3\), work on the interval up to the first such time. Instead of the prescribed edge, use the two paths starting at 3 and 19 in the five-bit convention, taking all extras lower. The initial values of \(h-tb\) are \(-1,1\). Their difference (second minus first) equals
\[
  \sqrt{1+4t a_1}\,(-x_2+2x_4-2S_0).
\]
At the last time the parenthesis is at most \((1+3\sqrt2)/2-8/3<0\), so one of these paths has a zero at a nonzero parameter. At most three of the first five coordinates start high there, hence their total plus \(S_0\) is at most \(3(1+\sqrt2)/2+1+4/3<7\).

Otherwise use the original joined paths. On a moving first-five axis, at most three other coordinates start high and the moving one is at most 1, so the sum is at most \(3(1+\sqrt2)/2+1/2+1+4/3<7\). On a moving extra axis the first five coordinates start at vertex 22, with three high coordinates. The switch from its lower to upper root adds at most 1 to \(S_0\), because \(1+4ta_i\in[0,1]\) on the chosen segment. The total is at most \(3(1+\sqrt2)/2+1+4/3+1<7\). The joined paths still give opposite signs at the two original ends.

This proves \(n+3\le Q_{\min}(n,2)\le n+7\). The constant seven is an upper bound for this construction.
