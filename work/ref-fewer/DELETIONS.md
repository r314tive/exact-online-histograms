# Every one-point deletion of the cyclic sixteen needs exactly three cubics

Use the coordinates and expressions on lines 5–13 of `../equations/GRID.md`. Write \(S\) for those sixteen points. For any simplex containing \(S\) in its interior, and any \(p\in S\),
\[
        e_{\mathcal P_3}(S\setminus\{p\})=3.
\]
The upper bound even holds on all of \(\mathbb R^3\). This statement does not require the surrounding box used in the proof for all sixteen. It is invariant under invertible affine changes of coordinates.

The calculation below has a standalone exact checker in [verify.py](verify.py). The successful log gives every residual polynomial and both ranks. A sign string lists \(x,y,z\) with − and + standing for −1 and 1. Cyclic permutations preserve \(S\) and \(h\). The six rows cover every deletion.

For the indicated rotation \((u,v,w)\) and polynomial \(L(x,y,z)\), use
\[
 g(u),\qquad F=A g(v)+a h+bL,\qquad G=B g(w)+c h+dL .
\]

| Deleted | uvw | L in original coordinates | (a,b,A) | (c,d,B) |
|---|---|---|---|---|
| `--0` | yzx | \(xy(x+y)-yz(z+1)\) | −1,−1,1 | −1,1,1 |
| `--+` | zxy | \(yz(z+1)\) | −1,1,1 | −1,2,1 |
| `-00` | yzx | \(x(x-1)(1+y)-2yz(z+1)+2xz(z-y)\) | 2,−1,2 | 0,1,1 |
| `-0+` | zxy | \((x-y)z(z+1)\) | −2,−1,2 | −1,−1,1 |
| `000` | xyz | \(x^2+y^2+z^2-1+x^2y+y^2z+z^2x-xyz\) | 1,1,1 | 0,1,1 |
| `00+` | xyz | \((x+1)z(z+1)\) | −1,−2,1 | 1,1,2 |

**Upper bound.** The first equation leaves three planes \(u=-1,0,1\). On each one \(\deg_w F\le2\) and \(\deg_w G=3\). A common real zero forces the determinant of the five coefficient rows \(F,wF,w^2F,G,wG\) in powers \(1,w,\ldots,w^4\) to vanish. Indeed at such a zero the respective power column lies in its kernel. A drop in the leading coefficient of \(F\) poses no problem for this implication.

For every row and plane this polynomial in \(v\) is nonzero. Discard its content and overall sign, then remove all powers of \(v+1,v,v-1\). The remainders in verified.log, in ascending coefficient order, are strictly positive. A single rational test proves this for all of them. For a remainder \(P\) of degree \(m\), the coefficients of
\[
    P(2+t),\qquad P(-2-t),\qquad
    (1+t)^m P\left(\frac{a+b t}{1+t}\right)
\]
are nonnegative with positive constant terms. Take each consecutive pair \(a,b\) from \((-2,-1,-1/2,0,1,2)\) in the last expression. These substitutions for \(t\ge0\) cover the real line. Thus \(v\) can only be −1, 0 or 1.

Finally take the gcd of the univariate restrictions of \(F,G\) for those nine pairs \((u,v)\) in each row. Its roots among −1, 0, 1 are precisely the marked \(w\) values other than the deleted point. After removing those factors with multiplicity the gcd is constant, except for two irreducible real quadratics. They are \(w^2-3w+4\) for `--0` at \((u,v)=(-1,1)\), and \(w^2+1\) for `--+` at \((u,v)=(1,0)\). This proves the claimed upper bound.

**Lower bound.** Let \(K\) be the space of cubics through the fifteen retained points. Evaluation on the twenty ordinary monomials of total degree at most three has rank fifteen modulo 101 in every row, hence also over the reals. The five polynomials
\[
    (f_1,f_2,f_3,f_4,f_5)=(g(x),g(y),g(z),h,L)
\]
vanish on those points. For each of the fifteen points and each pair of coordinate derivatives \(\partial_r,\partial_s\), take a row of ten entries indexed by \(i<j\),
\[
  (\partial_r f_i)(\partial_s f_j)-(\partial_r f_j)(\partial_s f_i).
\]
The resulting \(45\times10\) matrix has rank ten modulo 101 for each deletion class. In particular the five are independent, since otherwise the exterior square of their coefficient map would have a nontrivial kernel. They therefore form a basis of \(K\).

Two independent cubics in \(K\) have nonzero exterior product of their coefficient vectors. By the rank calculation some displayed row pairs nontrivially with it. Their two gradients are then independent at a marked point. The implicit function theorem produces a real arc of common zeros inside the simplex there. Dependent equations cannot do better, since they may be extended to an independent pair in \(K\). The argument uses arbitrary real replacements.

**Reproduction.** Run `nice -n 15 python3 -IBS verify.py` from this directory. The checker uses only the standard library, integer polynomial arithmetic, rational operations and modular row reduction. The search in `kernel.py`, `fibres.py`, `split.py`, `find.py`, `select.py` is separate and is not called by the proof checker. The initial incomplete `verify.log` is retained. The first checker erroneously required all reduced gcds to be constant. The final version tests the negative discriminants of the two residual quadratics and succeeds. No statement about equation count for smaller subsets follows merely by deleting one point.
