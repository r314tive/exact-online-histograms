# Inclusion minimality of the cyclic sixteen

**Proposition.** Let \(S\) be the cyclic sixteen in lines 5–13 of [GRID.md](../equations/GRID.md). Every proper subset of \(S\) can be defined on any compact set containing it by at most three real polynomials of total degree at most three. In particular, when the simplex contains the box used in the obstruction for \(S\), this example is minimal under inclusion. This does not imply minimum cardinality among arbitrary point sets.

The proof below combines interpolation for 65,270 nonempty subsets with an integer certificate for the remaining 264. Take the constant one for the empty set. All assertions are invariant under invertible affine changes of coordinates. The count 65,535 is \(2^{16}-1\), including the empty set.

## Interpolation

Use cyclic rotations of the coordinates, referring to the height as \(x\) and the other coordinates as the cell \((y,z)\). All cells with any point of \(S\) are the eight ternary pairs other than \(r=(1,1)\). Write \(J\) for the occupied cells of the desired subset, \(M\) for those with at least two desired heights, and \(B\subseteq M\) for those with three. No four ternary pairs lie on a line. No seven lie on a conic, since three would be in a row and the remaining four would have to be collinear. Any at most eight impose independent conditions on plane cubics by the separating argument at manuscript lines 935–952. Write \(\mathcal P_j\) here for polynomials of total degree at most \(j\) in the two cell coordinates.

**At most seven cells.** If \(1\le |J|\le7\), two plane cubics define exactly those cells by the planar construction at lines 954–991 of `../../equations/equations.tex`. For the third equation the following are sufficient.
* Evaluation on \(M\) is independent in \(\mathcal P_2\). Every single cell added to \(M\) preserves this independence.
* Evaluation on \(B\) is independent in \(\mathcal P_1\). Every double cell added to \(B\) preserves this independence.

Choose \(L\in\mathcal P_1\) vanishing on \(B\) and nonzero on each double cell, and \(Q_0\in\mathcal P_2\) vanishing on \(M\) and nonzero at each single cell. These choices just avoid finitely many proper linear conditions. Prescribe \(Q_1\in\mathcal P_2\) to be zero on \(B\) and \(-L(i+j)\) at every double cell with desired heights \(i,j\), meaning the value of \(L\) there multiplied by \(-(i+j)\). Use the third equation
\[
  x^3+tL x^2+(-1+tQ_1+t^2 Q_0)x+C_t=0.
\]
Choose \(C_t\in\mathcal P_3\) by prescribing values on \(J\). Use zero for triples and \(t L i j\) for doubles, and choose its value to give the prescribed root for a single. Triples retain \(x^3-x\). For a double the polynomial is
\[
           (x-i)(x-j)(x+i+j+tL).
\]
The last root escapes every bounded interval. On a single cell, division by the prescribed linear factor leaves a quadratic with dominant term \(t^2Q_0\) uniformly on bounded intervals in \(x\). Thus large positive \(t\) works simultaneously. The independent rank checks in [all.py](all.py) establish this case for 65,082 subsets.

**Eight cells without triples.** Take \(g(y),g(z)\) as the first two equations. Suppose \(B\) is empty and the heights at the single cells give points spanning affine three-space. Require the quadratic evaluations on \(M\cup\{r\}\) to be independent and to stay independent after adding each single cell separately. Choose \(L\in\mathcal P_1\) vanishing at \(r\) and nonzero on \(M\). Use
\[
              L x^2 + (Q_*+t Q_0)x+C_t=0.
\]
On doubles prescribe \(Q_*=-L(i+j)\) and \(C_t=L i j\), and set \(Q_*(r)=0\). Choose \(Q_0\) vanishing on \(M\cup\{r\}\) and nonzero on singles. On each single cell prescribe \(C_t\) for its desired root. Every extra root on a single cell tends to infinity, or the polynomial is eventually linear of nonzero slope.

We can also ensure \(C_t(r)\ne0\) for large \(t\), thereby excluding the unwanted ninth line. On the full ternary square the unique cubic evaluation relation is given by the nine nonzero weights \(\lambda_{yz}=\gamma_y\gamma_z\) with \(\gamma=(1,-2,1)\). The coefficient of \(t\) in \(\lambda_r C_t(r)\) is \(\sum_{j\,\mathrm{single}} \lambda_j s_j Q_0(j)\), where \(s_j\) is the height. This is not identically zero as a functional of the allowed \(Q_0\). Otherwise the coefficients \(\lambda_j s_j\) on single cells would extend to a quadratic relation by adjoining coefficients on \(M\cup\{r\}\), by elementary linear algebra. All such relations are weights \(\lambda\) multiplied by an affine form in \(y,z\). Indeed these form a three-dimensional subspace and quadratic evaluation has rank six. The single points would thus be coplanar. Avoid the extra proper linear condition when choosing \(Q_0\). This covers a further 188 subsets.

## Explicit certificates

For the remaining 264 subsets there are 92 cyclic orbits. A representative is encoded by a bitmask with bit zero for the first of the lexicographically sorted sixteen points, in the order printed by the verifier. A bit is one for a retained point. In [witnesses.json](witnesses.json) the six entries at a key are
\[
        (\text{search index},j,A,a,B,b).
\]
The search index is ignored. The cyclic rotation by \(j=0,1,2\) gives \((u,v,w)=(x,y,z),(y,z,x),(z,x,y)\), respectively. The three polynomials are
\[
      g(u),\qquad A g(v)+a(x,y,z),\qquad B g(w)+b(x,y,z).
\]
The coefficient vectors \(a,b\) use the seventeen exponent triples with each exponent at most two and sum at most three, ordered by the sum and then lexicographically. Their total-degree bound is explicit.

For each of three values \(u=-1,0,1\), form the five-row determinant in [DELETIONS.md](DELETIONS.md). After dividing out all powers of \(v,v-1,v+1\), the determinant has constant nonzero sign on the real axis. The gcd in \(w\) at each ternary \((u,v)\) then has the required grid roots, and also has constant nonzero sign after their removal. Both sign claims are verified by the same rational interval substitutions as in that proof. The checker doubles the tail cutoff and bisects bounded intervals as needed. This is an exact positivity proof, with maximum bisection depth seven in all-full.log. There are no additional real zeros anywhere in these explicit cases.

## Check

From this directory use `nice -n 15 python3 -IBS all.py`. The inputs are `all.py`, `verify.py`, `witnesses.json` and the referenced source text for its hash. The search scripts and intermediate search output are not used. The checker accounts for every nonempty proper subset exactly once under cyclic rotations, every exceptional orbit has an explicit witness, and no unused witness remains. The full run records hashes, counts by cardinality, and the environment. The proof uses the planar argument in the local manuscript and the exact computations. This is not a formal proof-assistant verification.
