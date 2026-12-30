# Why the counting endpoint fails also in many even degrees

This separate argument covers even \(D\ge4,\ n\ge3\). The quadratic case is in LOWER-2.md. It gives \(Q_{\min}\ge n+D+2\) in these ranges.

At \(Q=n+D+1\) set \(m=n+1\) and \(x_i=Qq_i-1\). On the hyperplane \(\sum x_i=D\), the \(\binom{n+D}n\) polynomials
\[
  F_\alpha=\prod_{i=1}^{m}\binom{x_i}{\alpha_i},\qquad |\alpha|=D
\]
form a cardinal basis on the integral nonnegative nodes. Exactly m nodes are omitted, so their functions form the full kernel basis. At an omitted pure vertex \(De_i\) write \(F_i=\binom{x_i}D\). If a mixed omitted function involves only indices with omitted pure vertices, then every direction with all those pure components nonzero and that mixed component zero is missed. Thus every omitted mixed index involves a retained pure vertex.

Let r be the number of retained pure vertices. There are exactly r omitted mixed indices. Every pair of retained pure indices needs at least one omitted mixed index supported precisely on that pair, or the whole segment lies in the common zero set. Thus \(r\le3\).

* For \(r=1\), put its retained coordinate equal to −1, and set one other coordinate needed by the mixed function to 0. Distribute \(D+1\) integrally among the other \(n-1\) coordinates with entries at most \(D-1\). This is possible since \((n-1)(D-1)\ge D+1\). All kernel functions vanish at this additional boundary point.
* For \(r=2\), the two mixed functions consist of a required pair function and another function involving at least one of the retained indices. Set the latter retained coordinate to 0 and the other retained one to −1. Distribute \(D+1\) as above, again getting an extra boundary zero.
* For \(r=3\) the mixed functions are the three pair functions. With \(n\ge4\) set retained coordinates to \(-1,0,0\), using \((n-2)(D-1)\ge D+1\) to distribute the rest. With \(n=3\), if all pair exponents are 2, requesting two nonzero pair functions and a third zero is impossible, since they are pairwise products of the three factors \(\binom{x_i}2\). Otherwise some endpoint of a pair has exponent at least 3. Put 2 there, −1 at the other endpoint, and 0 at the third retained index. The omitted pure coordinate is \(D-1\). All kernel functions again vanish.
* If \(r=0\) request a direction supported on \(F_1,F_2\) with values in ratio \(1:-1\). Every other coordinate is integral in \([0,D-1]\). Write \(x=x_1,y=x_2,k=x+y\), where k is integral and \(k\le D\). Neither x nor y is integral, since at integers both nonzero falling factorials would be positive. Thus \(-1<x,y<D\) unless one value is above D, in which case the other is negative and both values are positive for even D. For \(g(u)=\prod_{j=0}^{D-1}(u-j)\), when \(k\le D-1\) reflection and cancellation give
\[
  \frac{g(y)}{g(x)}
   =(-1)^{D-1-k}\prod_{\ell=1}^{D-1-k}\frac{x+\ell}{y+\ell}.
\]
The identity holds also at \(k=-1\) by telescoping the shift \(g(x+D-1-k)/g(x)\). A nonempty product of these positive factors has modulus one only if \(x=y\), which is impossible for opposite nonzero values. An empty product gives ratio 1. For \(k=D\) the ratio is \(-y/x\), also excluding the requested direction.

The missed line rules out a need for all m equations by the same kernel criterion. For odd \(D\) this last obstruction is absent, since \(g(D-1-x)=-g(x)\).
