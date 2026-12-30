# The counting endpoint is impossible for D=2

For \(n\ge4\), the common denominator satisfies **\(Q_{\min}(n,2)\ge n+4\)**. In particular the interval in BOOLEAN-DENOM.md can be shortened at both ends.

Write \(m=n+1\). If \(Q=n+3=m+2\), the points in \(x_i=Qq_i-1\) coordinates are selected from \(\sum x_i=2,\ x_i\ge0\) integral. The candidates are \(2e_i\) and \(e_i+e_j\). Exactly m candidates are omitted. On that hyperplane the functions \(F_i=x_i(x_i-1)\) and \(F_{ij}=x_ix_j\) are a cardinal basis up to nonzero scalars. Hence the full vanishing kernel has the m functions of the omitted candidates as basis. A missed projective direction allows one to cut the same set with at most \(m-1=n\) equations, by TeX 206–221, assuming the set is admissible. Throughout the full simplex, \(x_i\ge-1\) and \(x_i\le Q-1\).

Let r count retained pure vertices \(2e_i\), so precisely r mixed terms are in the kernel. Every pair of retained pure vertices must have its mixed term in the kernel, since otherwise the whole segment between those vertices vanishes. Thus \(\binom r2\le r\), or \(r\le3\).

* If \(r=0\), request nonzero coordinates only for \(F_1,F_2\), in ratio \(1:-1\). All other \(x_i\) are 0 or 1. Thus \(v=x_1+x_2\) is integral and \(x_1^2+x_2^2=v\). By Cauchy, \(0\le v\le2\). The three possibilities force \(x_1,x_2\in\{0,1\}\), a contradiction.
* If some kernel mixed term \(F_{ij}\) has both \(F_i,F_j\) in the kernel, request equal nonzero values of all three, and set all others to zero. This requires \(x_i-1=x_j\) and \(x_j-1=x_i\), impossible.
* With that case removed, \(r=1,2\) has an edge \(ij\) from a retained pure vertex i to a missing pure vertex j. In case \(r=2\), the only other mixed term is the edge joining the retained pure vertices. Set all components to zero except \(F_{ij}\) and \(F_j\), asking for \(F_{ij}\ne0,\ F_j/F_{ij}=-1+1/Q\). The other retained pure coordinate, if present, must be zero since \(x_i\ne0\). Every coordinate outside i and j is therefore 0 or 1. But
\[
  x_i+x_j-1=x_i/Q
\]
is an integer of absolute value strictly below one, contradicting \(x_i\ne0\). This argument uses the actual bounded simplex, so compactness of the domain matters.
* For \(r=3\) the mixed terms are exactly the three edges of the retained triangle. Request two of them nonzero and the third zero. This is impossible for pairwise products.

These cases exhaust the possibilities. The proof uses the fixed number \(N=\binom{n+1}2\) and the standard simplex as required.
