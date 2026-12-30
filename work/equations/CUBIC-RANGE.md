# Reversal of the cubic answer after dimension ten

For \(11\le n\le32\) the denominator minimum is \(n+5\) for the closed standard simplex, degree three and exactly \(N=\binom{n+3}3-n-1\) retained interior points. This contrasts with \(n+4\) for \(4\le n\le10\). The upper bound is the cyclic exchange of [ONE-UNIT-3.md](../ref-denom/ONE-UNIT-3.md).

For the lower bound Q must be at least \(n+4\) by counting. At equality the mixed omissions are impossible by [LOWER-EVEN.md](../ref-denom/LOWER-EVEN.md), first four paragraphs and the cases \(r=1,2,3\) for \(n\ge4\), which are independent of parity and use only \((n-2)(D-1)\ge D+1\). Thus the sole possible kernel is the one in [CUBIC-LOW.md](CUBIC-LOW.md), with \(g(x)=x(x-1)(x-2)\) in every coordinate and all coordinates summing to 3.

We exclude the line \((1,-b,\ldots,-b)\) with \(b=4/125\) for \(n=11\), \(b=1/(10n)\) for \(12\le n\le29\), and \(b=11/(125n)\) for \(30\le n\le32\). Suppose \(g(x)=t\ne0\) in the first coordinate and \(g(y_i)=-bt\) in all others. Every coordinate is at least \(-1\), so \(t\ge-6\).

If all passive roots coincide at q, then
\[
  g(q)+b g(3-nq)=0,\qquad -1\le q\le 4/n .
\]
This covers in particular the case where there is only one real branch. Its constant term is \(6b\ne0\). A Sturm count on the entire indicated interval shows there is no such \(q\). Otherwise all passive variables come from a triple of real roots, counting multiplicity. Let the middle root be \(1+z\). The other two are \(1-z/2\pm\sqrt{4-3z^2}/2\) by division. Necessarily
\[
 |z|\le1/\sqrt3,\qquad z^3-z=-bt\le6b .
\]
For \(i,j,k\) roots of lower, middle and upper type respectively, \(i+j+k=n\), we have
\[
 x-1=A+C\sqrt H,\quad
 A=2-n+(n-3j)z/2,\quad C=(i-k)/2,\quad H=4-3z^2.
\]
Thus
\[
 [b(A^3+3AC^2H-A)+z^3-z]^2
      - H[b C(3A^2+C^2H-1)]^2=0.
\]
Interchanging i and k gives the same necessary equation. The program [cubic_cert.py](cubic_cert.py) checks every triple with \(i\le k\). It enlarges the z interval to a rational interval containing zero, with its lower endpoint l in \((-1/\sqrt3,0)\), \(l^3-l>6b\), and its upper endpoint strictly above \(1/\sqrt3\). On the original middle-root interval the cubic \(z^3-z\) decreases, so the enlarged interval is sufficient. The polynomial has degree at most six and is recovered up to nonzero scale by seven exact evaluations. After stripping all powers of z, Sturm's theorem gives zero distinct real roots on that interval for every triple, with nonzero values at both endpoints. Since \(z=0\) implies \(t=0\), this excludes all cases.

The test reads the exact rational polynomial primitives in [subsets.py](subsets.py). Its n=10 control makes the exclusion test fail as expected. The proof does not extrapolate in n.
