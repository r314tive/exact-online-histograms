# Independent audit of the odd-degree endpoint

**Revision check.** The current `equations/ODD.md`, SHA256 `fcab7c72850b665bd980118436a6aeb313646dc97fbd3788f4c222b32447b527`, fixes the only material issue I found. I compared the two files directly. The new signs in lines 41, 43 and 49 have exactly the required parity. No other changes were present. There is no outstanding objection to the asymptotic theorem.

**Independent strengthening.** The proof below gives a purely analytic bound of 199. The separate [finite extension](FINITE.md) and [exact verifier](verify15.py) reduce it to **15**. The unrestricted number of coordinates is handled analytically throughout.

Earlier version of the argument, SHA256 `3b6450e87e5ce01c71bc96659800b792c53d723bed04c79a3e1dc673b2fd3f1d`. I used `an earlier draft of the equations paper` for the real, fixed-degree simplex setting and the avoidance criterion (especially lines 95–110, 204–221). This is a mathematical check, without a proof assistant or a literature search. Denominator here means one common positive integer in **barycentric coordinates**, i.e. on the standard rational simplex. This convention matters on arbitrary affinely equivalent simplices.

**Verdict.** The assertion survives the audit. There was a genuine sign error in the first case, harmless after the local correction already applied. Below I give an elementary proof with the uniform explicit bound **odd \(D\ge199\)**, and an easier variant for \(D\ge251\). The bounds are sufficient, not claimed sharp.

## Line audit

- 3–10. All degree-\(D\) cardinal polynomials on the sum-\(D\) hyperplane evaluate as Kronecker deltas on full lattice nodes. There are exactly as many as the dimension, and \(p(x_i)=D\binom{x_i}D\). The leading simultaneous equations are \(x_i^D=0\) for every \(i\), impossible at infinity. Each affine common root is simple even before restriction by the diagonal Jacobian. There are at most \(\binom{Q'-1}n\le\binom{n+D-1}n\) interior nodes at \(Q'<Q\) (zero if \(Q'\le n\)). The gap is \(\binom{n+D-1}{n-1}-n-1>0\) already for \(D\ge3,n\ge2\). The direction criterion applies also against arbitrary real replacements.
- 12–21. Correct inverse slopes, odd reflection, one critical point per gap by Rolle and degree, and \(s\) range. The normalized first entry is chosen at maximal absolute value, including ties. In my alternative proof below, choose the second entry to have second largest absolute value.
- 23–37. The single-step ratio estimate follows from the minimum and maximum of \((u+1)/(D-1-u)\) on the previous gap. The overlap for successive \(h,h+2\) has width \(0.12(h+1)-0.06>0\). For \(h=0\), the text correctly treats \(0.4<L<0.47\) separately, with at least \(0.03\) limiting slack. At \(0.47\) use \(h=2\). For \(h=1\) the upper ratio is identically 1. For \(h\ge1\) the \(u\)-selection works by continuity, and adding \(h\pm1\) errors of size \(O((1+h)/D)\) gives the claimed uniform \(o(1)\). Both index margins remain strict.
- **39–49.** Since \(s=D-2i-h\), it is odd exactly when \(h\) is even. For example \(h=1\) gives even \(s\). Replace the term \(-C_sa_3\) in line 41 by \(\mathbf{(-1)^{h+1} C_s a_3}\), replace “Here s is odd” in line 43 by “Here \((-1)^s=(-1)^{h+1}\)”, and replace \(C_s a_3\) on the right of (2) by \(\mathbf{(-1)^h C_s a_3}\). This factor is fixed for the whole block.
- 43–45. The two paths are legitimate. On the first \(t\) has sign \((-1)^i\), on the second sign \((-1)^j\varepsilon=-(-1)^i\). A stationary coordinate at a tied capacity simply follows the same inverse branch back after the maximum. No differentiation at the turning point is needed. The leading nonzero defect near zero has prescribed sign by the positive terminal value and continuity. This forces \(d_i=0\) without strict slope assumptions. The negative exterior at zero is safe since \(M_0\le1<D\).
- 47–53. The corrected right side is still monotone, in either direction. Four consecutive identities already suffice. With no zero at most one adjacent pair fails to alternate. With one internal zero, its two neighbours have equal parity and opposite signs of the parenthesis, so deleting the zero still leaves alternation. An endpoint zero also leaves three alternating terms. At \(h=0,\rho=1\) swap *every* remaining coefficient into position 3. Each must vanish. The reflected witness has nonzero first entry under \(p\).
- 57–67. The expansions and bounds hold with constants independent of \(n\). The branch through zero on its negative ray goes below \(-1\) for inputs below \(-D\). This only happens as an auxiliary expression when computing the positive exterior \(Z\), never as an actual point coordinate. For nonzero roots through \(D-2,2\), the absolute reciprocal-distance sum is at most \(2H\), sufficient for the product bound and its derivative.
- 69–81. The argument for \(\sigma>-5/4\) uses only inverse inputs of size \(O(D\mu)\) other than the first, and the first stays above \(-1\). The ratio \(\xi/v_*\ge \exp(H\xi)\ge\sqrt e\) is enough without a limit. The derivative for the pair \(D-2,2\) is exactly the one stated, since \((-1)^{D-2}C_{D-2}=-(D-1)\) replaces one slope 1. The exceptional all-equal case cannot occur for \(n\le D\).
- 83–98. The comparison uses \(p(D+2)=U(D+2)/2>2U\). The derivative on the positive exterior is 1 at 0. The sign of both paths and their difference are correct. Summing the remainders uses \(\sum |a_\ell|^3\le\mu V\), not a bound proportional to the number of coordinates. The second difference removes the unrestricted signed sum exactly. The last product has indices \(2,\ldots,D+1\), and is at most \(\sqrt{2/(D+2)}\). The case \(V=0\) has \(R=0\).

## A proof with a concrete degree bound

Use the notation of the draft, with \(m\ge3\), \(D\ge199\) odd, and \(1=|a_1|\ge \rho=|a_2|\ge |a_\ell|\) for \(\ell>2\), \(a_1=1\). Write \(K=(D-1)/2\), \(H=\sum_{r=1}^{D-1}1/r\), \(B_r=(-1)^r C_r\). Assume a missed direction. All contradictions below use strictly interior points.

### One short interval argument in place of lines 16–37

For \(1\le k\le K-1\),
\[
 \frac{k}{D-k}\le\frac{M_k}{M_{k-1}}\le\frac{k+1}{D-k-1},
 \qquad M_K=M_{K-1}.
\]
In particular the ratios are nondecreasing. This follows by shifting one unit as in the draft and reflecting the middle gap. For \(0<A<K-1\) integer, the logarithm bound \(\log((1+z)/(1-z))\ge2z\) gives
\[
  \log(M_A/M_{K-1})\ge\sum_{k=A+1}^{K-1}\frac{2(D-2k-2)}D
   = \frac{2(K-1-A)^2}D.                                      \tag{a}
\]
If \(\rho\ge M_{K-1}/M_A\), take \(h=0,2,\ldots\) for negative \(a_2\), or \(h=1,3,\ldots\) for positive \(a_2\), ending at the last \(h\le K-A-1\) of the required parity. For some such \(h\),
\[
          M_{A+h+1}/M_A\le\rho\le M_{A+h-1}/M_A.             \tag{b}
\]
Indeed successive endpoints are identical, the initial upper endpoint is at least 1, and the final lower endpoint is \(M_{K-1}/M_A\). For \(h\ge1\) the ratios in (1) are nondecreasing in \(i\) by the nondecreasing one-step ratios. Thus (b) gives (1) for both \(i=A,A+1\), \(j=i+h\). For \(h=0\) only the lower bounds matter since \(\rho\le1\), and the same conclusion holds. This includes all capacity ties.

In either row choose starting roots \(i,j\) and distribute the remaining sum \(s=D-i-j\) among the other coordinates. Any residual root in \([0,j-1]\) has both needed capacities at least \(M_{j-1}\) (at zero the negative exterior is sufficient). Its input is bounded by \(\max(\rho M_i,M_j)\le M_{j-1}\). The draft's two paths therefore imply
\[
       (-1)^i(C_i-\rho C_j)+\sum_{\ell=3}^m B_{r_\ell}a_\ell=0       \tag{c}
\]
for every such allocation. In fact (c) works whenever (1) holds and \(j\le K\).

### Comparable entry with \(m\ge4\)

Take \(A=\lceil(D+4)/4\rceil\), threshold \(\rho\ge D^{-4}\). By (a), the logarithmic range is at least \((D-13)^2/(8D)>4\log D\) for \(D\ge199\) (check at 199, derivative of the difference positive). Here \(2\le s\le2(i-2)\). Pick any pair among \(\ell\ge3\), with coefficients \(c,d\). Allocate \(r,s-r\) to them and zeros elsewhere, using \(r=\lfloor s/2\rfloor-1,\lfloor s/2\rfloor,\lfloor s/2\rfloor+1\). Every such index is in \([0,i-1]\). Subtract consecutive equations (c). The identity \(B_{u+1}-B_u=(-1)^{u+1}\binom D{u+1}\) gives
\[
        \binom D{r+1}|c|=\binom D{s-r}|d|
\]
for two successive \(r\). The left coefficient strictly increases while the right strictly decreases. Hence \(c=d=0\). Every residual coefficient vanishes, and \(C_i/C_{i+h}=\rho\) for two consecutive \(i\). For \(h>0\) this violates strict increase. For \(h=0\) it gives precisely the reflected case \(a_2=-1\) of line 53.

### Comparable entry with \(m=3\)

Take \(A=\lceil(D+2)/3\rceil\), threshold \(\rho\ge1/(8DH)\). By (a) the logarithmic range is at least \((D-17)^2/(18D)>\log(8D(1+\log D))\) for \(D\ge199\) (again increasing difference). We have \(s\le j-1\), so use \(r_3=s\). If \(a_3=0\), the preceding two-row argument finishes. Otherwise
\[
            (-1)^i(C_i-\rho C_{i+h})=(-1)^h C_s a_3           \tag{d}
\]
has a nonzero right side of fixed sign. For \(h=0\) this is impossible at two consecutive indices.

If \(1\le h\le D/30\), one of \(i=A-1,A+2\) also satisfies (1). Indeed all candidate rows have \(0\le s\le j-1\), since \(3A+2h\ge D+4\), and \(j\le K\). It suffices that the lower endpoint at \(A+2\) not exceed the upper endpoint at \(A-1\). Equivalently
\[
       \frac{M_{A+h+2}}{M_{A+h-2}}\le\frac{M_{A+1}}{M_{A-1}} .
\]
The left side is at most \((2/3)^4\) because \(A+h+3\le 2D/5\). The right side is at least \(1/4\) because \(A\ge D/3\). Three consecutive identities (d) are impossible since \(C_i/C_{i+h}\) strictly increases, and the required signs of \(C_i-\rho C_{i+h}\) would alternate twice.

If \(h>D/30\), for each of the two rows,
\[
 \frac{C_s}{C_j}\le\frac{C_s}{C_A}
 \le (A/(D-A))^{A-s}\le 0.52^{2+D/30}<1/D
\]
using \(A\le(D+4)/3\). Equation (d) and \(|a_3|\le\rho\) put both ratios \(C_i/C_j\) in \(\rho(1-1/D,1+1/D)\). But their quotient is
\[
  \frac{C_{i+1}/C_{j+1}}{C_i/C_j}
 = 1+\frac{hD}{(D-1-j)(i+1)}\ge 1+\frac{4h}D>
 \frac{D+1}{D-1}.
\]
This is a contradiction.

**Shorter cutoff 251.** For odd \(D\ge251\) one may instead use \(A=\lfloor7D/20\rfloor\) when \(m=3\). The lower bound (a) exceeds \(0.04D>\log(8D(1+\log D))\). Now \(C_s/C_j\le(7/13)^{D/20-3}<1/D\) in both rows, so the extra-row argument can be deleted. In the case \(m\ge4\) the bound \((D-13)^2/(8D)\) even exceeds \(5\log D\), allowing the original \(D^{-5}\) threshold.

### Small entries with \(m=3\)

Suppose \(\rho<1/(8DH)\). Take \(T=p(D+1/(2H))\le D\exp((H+1/D)/(2H))<2D\) by shifting from \(p(D)=D\). The shift uses the product over \(1,\ldots,D\). The positive branch through zero exists up to at least \(1/(4H)\), since at \(\xi=1/(2H)\) the product for \(p(\xi)\) is at least \(1-H\xi=1/2\) after removing \(\xi\), and \(p\) increases on \([0,\xi]\). For \(0\le t\le T\), the last two inputs have size at most \(1/(4H)\), so \(X(a_\ell t)\ge a_\ell t\). On the right exterior \(Z(t)\) the initial defect is \(-1\), and the final defect is at least \(1/(2H)-2\rho T>0\). This realizes the direction.

### Small entries with \(m\ge4\), uniform in \(m\)

Assume \(\mu<D^{-4}\). The draft's proof works with the following constants. Put \(U=D(D+1)\), \(H\le1+\log D<D/30\). At root \(k\) write
\[
    p(k+z)=B_k^{-1} z\,P_k(z),\qquad
    P_k(z)=\prod_{0\le r<D,\ r\ne k}(1+z/(k-r)).
\]
For \(k=0,1,D-2,D-1\) and \(|v|\le2U D^{-4}\), use \(|z|\le2 C_k |v|\le4/D\). For \(k=2\) use only \(|v|\le D^{-4}\), when \(|z|\le D^{-2}\). On each such box \(P_k\ge1-2H|z|>1/2\) and \(|zP'_k/P_k|\le2H|z|/(1-|z|)<1\). This proves existence of each required branch and \(|X_k(v)-k|\le2 C_k|v|\).

For \(k=0\), \(|x|=|X(v)|\le 5D^{-2}\) and \(H|x|<0.001\). Then \(|P_0(x)-1+Hx|\le(Hx)^2 e^{H|x|}/2\) gives
\[
    0.99H v^2\le X(v)-v\le 1.01H v^2 .                       \tag{e}
\]
Indeed divide \(x(1-P_0(x))\) by \(Hx^2P_0(x)^2\) away from zero.

First apply line 69 to get \(\sigma>-5/4\). Take \(\xi=1/(2H)\), \(v_*=p(\xi)\). The logarithmic derivative is positive up to \(\xi\) since \(x\sum_{j=1}^{D-1}1/(j-x)\le xH/(1-x)<1\). The product gives \(\xi/v_*\ge e^{H\xi}=\sqrt e\). In the tests with initial pairs \(D-1,1\) and \(D-2,2\), replacing the two linear contributions in \(\sigma v_*\) incurs absolute error at most \(2D^2\mu v_*\), by the branch bounds. All other terms are bounded below by the linear contributions by (e). The endpoint defect is positive since \(\sqrt e-5/4-2D^{-2}>0\). Thus every derivative \(1+\sigma-D a_k\) is nonnegative. They cannot all be zero, by line 81 with \(D^{-4}\) in place of \(D^{-5}\). This uses the branch at root 2 only up to \(v_*\mu<D^{-4}\).

Fix a strictly positive derivative. As in lines 83–87 the right-exterior defects with and without that \(k\) at 1 are respectively positive and negative for \(0<t\le2U\). In particular
\[
 R(U)>-2.02,\qquad R(2U)<-1,
\]
because \(Z(U)=D+1\), \(Z(2U)>D+1\), and the correction at \(U\) differs from 1 by at most \(2D\mu U<0.02\). Put \(W=HVU^2\). By (e),
\[
  1.94 W\le R(2U)-2R(U)<3.04,\qquad
  \sigma U\ge R(U)-1.01W>-4 .
\]
Finally \(t=p(D+1/2)\) satisfies \(t/U\le\sqrt{2/(D+2)}\). Thus \(R(t)\ge \sigma t>-4\sqrt{2/(D+2)}>-1/2\), contrary to the negative defect. No division by \(V\) occurs. No constant depends on the number of entries.

## Verification scope

This report proves a sufficient cutoff by inequalities. It neither asserts minimality of 199 nor classifies smaller odd degrees. No network, external service or theorem prover was used. The two versions of the draft and the definition and criterion in the earlier manuscript are the only project inputs. The computer-assisted extension is documented separately. The sole material correction to the original asymptotic proof is the parity factor in (2) and its derivation.
