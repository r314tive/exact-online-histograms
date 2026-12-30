# Common barycentric denominators in odd degrees, n ≥ 3

**Вердикт.** Для нечётных \(D\ge9\) аналитическую часть [LOWER.md](../ref-odd15/LOWER.md) принимаю. Порог **9 точен** для единого утверждения по всем \(n\ge3\). Для 5 и 7 получаю следующую полную классификацию в этих размерностях.

| \(D\) | \(Q_{\min}=n+D+2\) | \(Q_{\min}=n+D+1\) |
|---|---|---|
| 5 | \(27\le n\le54\) | \(3\le n\le26\) or \(n\ge55\) |
| 7 | \(56\le n\le79\) | \(3\le n\le55\) or \(n\ge80\) |
| odd \(D\ge9\) | never | all \(n\ge3\) |

Контрпримеры к достижимости нижней границы начинаются с прямых \((1,-7/1250,\ldots,-7/1250)\) при \((D,n)=(5,27)\) и \((1,-1/2000,\ldots,-1/2000)\) при \((7,56)\). Все исключённые прямые проверяются на **замкнутом** симплексе. Для доказательства достижимости использую и границу симплекса. Узлы во всех случаях строго внутренние. Плоскость не рассматривал.

The new arguments are in §§1–7. They use rational polynomial certificates in [estimates.py](estimates.py) and [certificate.py](certificate.py). A separate [shifted-polynomial check](branchcheck.py) verifies the crucial displacement ratios and derivatives directly from the defining polynomial. The upper bound by one additional unit is the existing [degree-5 construction](../ref-denom/ONE-UNIT-45.md) and [degree-7 construction](../ref-denom/ONE-UNIT-6.md). The new classification of when the counting bound works does not depend on these constructions. See §8 for audit notes.

## 1. The unique grid that needs testing

Use the normalization of [ODD.md](../equations/ODD.md) lines 3–12. There are exactly \(N=\binom{n+D}{n}-n-1\) distinct interior nodes. A common barycentric denominator below \(n+D+1\) gives at most \(\binom{n+D-1}n<N\) interior nodes. At that endpoint put \(x_i=(n+D+1)q_i-1\) in all \(m=n+1\) barycentric coordinates. Thus \(\sum x_i=D\), \(x_i\ge-1\) on the **closed** simplex, and one omits exactly \(m\) nonnegative integer tuples. The cardinal polynomials \(F_\alpha=\prod_i\binom{x_i}{\alpha_i}\), \(|\alpha|=D\), for the omissions give the full degree-\(D\) kernel. If a direction is missed by the nonzero evaluations of a kernel basis then projection along it leaves \(n\) equations with the same common zeros. If every direction occurs then any \(n\) kernel elements have an additional common zero.

For the counterexample ranges \(n\ge27\) all omissions must be pure. This is the parity-independent part of [LOWER-EVEN.md](../ref-denom/LOWER-EVEN.md). Briefly, an omitted mixed tuple supported only on omitted pure vertices would give a missed direction by requesting all the corresponding pure values nonzero and the mixed value zero. If \(r\) pure vertices remain, there are \(r\) mixed omissions. Each retained pair requires a mixed omission supported precisely on that pair to avoid an entire extra segment. Thus \(r\le3\). For \(r=1\) set the retained coordinate to \(-1\) and a second coordinate used by the mixed omission to 0. For \(r=2\) set a retained coordinate used by the second mixed omission to 0 and the other to \(-1\). For \(r=3\) set the three retained coordinates to \((-1,0,0)\). In each case distribute \(D+1\) integrally among the rest with entries at most \(D-1\), possible since \((n-2)(D-1)\ge D+1\). This gives an extra boundary zero.

When all pure vertices are omitted the kernel basis is \(p(x_i)\), with
\[
 p(x)=\prod_{j=0}^{D-1}(x-j)/(D-1)!,\qquad
 P(x)=-p(-x)=x\prod_{j=1}^{D-1}(1+x/j).
\]
Its common zeros are exactly the retained nodes. Normalize a putative missed direction to \((1,-b_1,\ldots,-b_n)\), with \(\rho=\max |b_i|\le1\). We seek a nonzero parameter \(t\) with first value \(t\), other values \(-b_i t\), and zero defect, meaning coordinate sum minus \(D\). Put \(X_k\) for the inverse of \(p\) through \(k\) up to the adjacent extrema, \(X=X_0\), \(Y(u)=-X(-u)\), the increasing inverse of \(P\). The inverse Y is concave since the rightmost root of the second derivative of P lies strictly to the left of the rightmost root of its first derivative, by Rolle. The right exterior inverse is \(Z(t)=D-1+Y(t)\) for \(t\ge0\). Write \(c(t)=Z(t)-D=Y(t)-1\). Let \(M_k=\max_{[k,k+1]}|p|\), attained at \(A_k\), \(K=(D-1)/2\), \(M=M_{K-1}=M_K\). Reflection and the shift identity in LOWER.md give \(D>M_0>\cdots>M_{K-1}\).

## 2. Two significant coordinates

For \(D=5,7\) the chain in LOWER.md §1 still works with one exceptional row. If \(\rho\ge M/D\), choose the second coefficient \(a_2=-b_i\) of magnitude \(\rho\). Set \(M_{-1}=D\). Pick \(0\le i\le K-1\) and \(j\in\{K-1,K\}\) so that
\[
 M/M_{i-1}\le\rho\le M/M_i,\qquad
 (-1)^{j-i}=-\mathrm{sgn}(a_2).
\]
Start from \((i,j,r_3,\ldots,r_m)\) with residual indices totaling \(s=D-i-j\). Move coordinate 1 through its upper gap and return all stationary branches to their starting roots. Then do the same for coordinate 2. The other distinguished coordinate moves initially into its lower gap, with capacities guaranteed by the displayed bounds. Every residual input is at most \(M\) in absolute value. Equality at the left exterior capacity is permitted because the simplex is closed. Initial signs of \(t\) are opposite, terminal defects both \(+1\), hence missing the line forces
\[
 (-1)^i(C_i-\rho C_j)+\sum_{\ell=3}^m B_{r_\ell}a_\ell=0,
 \qquad C_u=\binom{D-1}u,\quad B_u=(-1)^u C_u .
\]
When \(2\le s<D-1\), allocating \(r,s-r\) on any two residual slots at \(r=0,1,2\) forces both their coefficients to vanish. The two difference rows have absolute entries \((D,\binom Ds)\), \((\binom D2,\binom D{s-1})\) and unequal ratios.

A direction supported on just two slots is always realized when \(n\ge3\). For positive ratio use \((-u,-1+u)\), \(0<u<1\). The ratio runs from \(+\infty\) to 0. For negative ratio of modulus \(<1\) use \((-u,u)\), with limiting ratios \(-1,0\). Supply the residual \(D+1\) or \(D\) on two integral roots. For ratio \(-1\) take \((u,D-1-u,1,0,\ldots)\).

The exception \(s=D-1\) is \(D=5,i=0,j=1\). Now \(B_r=B_{4-r}\) forces the sum of any two residual coefficients to vanish. If at least three remain then all vanish. Otherwise a nonzero pair gives \((1,1/4,a,-a)\) up to permutation, \(a>0\). Start at \((0,3,0,2)\) and move the first slot through its upper gap. All stationary inputs are at most \(M_0/4<M\). The initial derivative is \(-5a\), terminal defect \(+1\), a contradiction. This proves \(\rho<M/D\).

## 3. Necessary conditions in the dominant case

For reference, the following decimals denote rationals. All scalar comparisons are checked by [estimates.py](estimates.py).

| \(D\) | \(\mu>M/D\) | \(z_* > X(M)\) | \(q\) | \(h\) | \(C\) |
|---|---|---|---|---|---|
| 5 | .012 | .07 | .35 | .037 | .036 |
| 7 | .0025 | .019 | .20 | .022 | .007 |

Let \(R_-= \sum_i X(D b_i)\), \(\sigma=\sum_i b_i\), and take the first coordinate from 0 to \(-1\) along the left exterior, i.e. \(t\) from 0 to \(-D\). All stationary branches exist because \(D\rho<M\). Starting a single stationary slot at \(D-1\) and all others at zero gives negative defect throughout, hence
\[
 D\sigma\le R_-<2+X(D b_i)+X(-D b_i)\le 2+2z_*.
\]
Here \(X(u)\ge u\) and \(X_{D-1}(u)=D-1-X(-u)\). Starting the stationary slots at any roots \(k_i\) of total \(D+1\) gives positive defect throughout, so
\[
 R_->\sum_i \big[X(D b_i)+k_i-X_{k_i}(D b_i)\big].                   \tag{1}
\]
Strictness uses absence of a witness even on the boundary.

Now take the first coordinate on the right exterior \(Z(t)\). Starting all stationary slots at zero gives negative defect, whereas starting any one slot at 1 gives positive defect for all \(t>0\) while the branches exist. Indeed the latter initial derivative is \(1-\sigma+D b_i>0\) by the bound just proved. With \(R(t)=\sum_i Y(t b_i)\) this gives
\[
 c(t)<R(t),\qquad R(t)<c(t)+X_1(-t b_i)+Y(t b_i).                   \tag{2}
\]
The lower test at \(t=p(D+.45)<M_0/\mu\) implies \(\sigma>.45/t>3\mu\) since \(Y(u)\le u\). Thus there are at least four positive \(b_i\). Sort in decreasing order and put \(v=b_1>0,\ T=D/v,\ x_i=T b_i\) for the **rescaled coefficients** below, with \(x_1=D\). If \(b_n<0\) then \(-b_n T<M_0\). Otherwise the last stationary roots 0 and 1 coalesce at \(t=M_0/(-b_n)\le T\), contradicting both strict signs in (2). Thus \(x_n>-M_0\) and the all-zero branches exist throughout \([0,T]\). Applying the lower test now at \(p(5.6)\) or \(p(7.5)\) gives
\[
 \sigma>h,\quad \sum_i x_i>hT,\quad R(T)>c(T).
\]
If \(x_n<M_0\), the last anchor in (2) exists at \(qT\), since \(qM_0<M_1\), giving
\[
 R(qT)<c(qT)+
 \begin{cases}
 1,&x_n\le0,\\
 1.55,&x_n>0 .
 \end{cases}                                                       \tag{3}
\]
For the positive case use \(A_1+qM_0<1.55\).


## 4. Small dimensions

For a positive \(b_i\) write \(z_i=X(D b_i)>0\), \(L_k(z)=z+k-X_k(p(z))\). In (1) the contribution of slot \(i\) at root \(k\) is \(L_k(z_i)\). For odd \(k\) the function \(L_k(z)-z\) increases. Entries with \(b_i\le0\) contribute nonpositively to \(R_-\).

**Degree 7.** Write \(w_j=j-X_j(p(z))\) for \(j=1,3\) and \(H=\sum_{j=1}^{D-1}1/j=2.45\). Then \(p(z)\ge z(1-Hz)\) and
\[
 p(1-w)\le (w/6)(1+1.3w),\qquad p(3-w)\le (w/20)(1-w^2)
\]
for the displacements in question. The first follows by expanding \((1-w^2)\prod_{r=2}^5(1+w/r)\), whose terms of degree at least two are nonpositive. The second follows by pairing. Thus \(w_1\ge6z-61.5z^2\) by considering \(w_1\le6z\) and \(w_1>6z\) separately. Also \(w_3\ge19z\) and then \(w_3\ge20z-49z^2+19^3 z^3\). Consequently
\[
 2L_3(z)+2L_1(z)>55z
\]
since \(110.5^2<2\cdot19^3\). Put roots \(3,3,1,1\) on the first four slots in (1). At \(z=z_4\), the lower bound is greater than \(55z+\sum_{i=1}^4(z_i-z)\), whereas \(R_-\le nz+\sum_{i=1}^4(z_i-z)\). Thus \(n\ge56\).

**Degree 5.** Here \(H=25/12\) and \(p(1-w)=(w/4)f(w)\), where \(f(w)=(1-w^2)(1+w/2)(1+w/3)\) increases on \([0,1/4]\) by differentiation. Comparing at \(w=3z\) and \(w=10z/3\) with \(p(z)\ge z(1-Hz)\) gives respectively
\[
 L_1(z)>4z\quad (0<z<.07),\qquad L_1(z)>(13/3)z\quad(0<z\le.036).
\]
If at most five entries are positive, put roots \(1,1,1,3\) on the top four entries in (1). Just the first three terms exceed the sum of all positive \(z_i\). Otherwise put 1 on each of the top six. As before, using \(z=z_6\), a missed direction with \(n\le26\) would force \(z>.036\).

There is one more test, indispensable for 25 and 26. Start the left exterior using roots 2 on slots 1 and 2, root 1 on slot 6, all others zero. Its initial derivative \(1-\sigma-5(b_1+b_2)+5b_6>0\) by §3. Since \(t\) is negative, the defect stays negative. At \(-D\),
\[
 1>R_--L_1(z_6)-L_2(z_1)-L_2(z_2)>28z_6>1.
\]
Indeed (1) with six ones gives \(R_--L_1(z_6)>20z_6\), and \(-L_2(z)>4z\) follows from \(X_2(p(z))-2\ge6p(z)>5z\) by pairing the factors at 2. Thus \(n\ge27\).

## 5. Large dimensions

### 5.1. All rescaled coefficients at least \(M_0\)

Suppose \(x_n\ge M_0\) and put \(\tau=M_0/b_n\le T\), \(d=Y(M_0)\), \(a=A_0\), \(B=A_{D-2}+d=D-1-a+d\). At \(\tau\) use the last stationary root \(D-2\). Its branch reaches the extremum in its upper gap. The initial defect was \(D-3>0\), so
\[
 nd\le\sum_i Y(\tau b_i)< Z(\tau)-D+B .
\]
Thus \(z=Z(\tau)>z_0=1+a+(n-1)d\). The secant of convex \(P\) on \([d,1]\), with slope \(k=(D-M_0)/(1-d)\), gives
\[
 \sigma < \frac{nM_0+k(z-z_0)}{p(z)}
             \le\frac{nM_0}{p(z_0)}<h
 \quad\text{for}\quad
 n\ge N_*=\begin{cases}55&D=5,\\80&D=7.\end{cases}                 \tag{4}
\]
To see both monotonicities, \(z_0>D\) in these ranges and
\(p'(z_0)/p(z_0)\ge D/(z_0-(D-1)/2)>D/(nd)\). Also \(D M_0/d>k\). Hence the first ratio decreases from \(z_0\) onwards by convexity of \(p\) on the right ray, and \(nM_0/p(z_0)\) decreases in \(n\). For \(D=5\) use \(a>.355,\ .119<d<.12,\ M_0<.1514\) and for \(D=7\) use \(a>.321,\ .1039<d<.105,\ M_0<.1332\). Direct substitution at \(N_*\) proves (4), contradicting §3.

### 5.2. A small or signed last coefficient

Assume \(x_n<M_0\). In fact this case is impossible in **every** dimension here. Define
\[
 F(x)=X(v x)/v,\quad G(x)=Y(qx)-qY(x),\qquad -M_0<x\le D.
\]
Then \(Y(x)\le x\le F(x)\le x+Cx^2\), with \(C\) in §3. To verify the last bound, at \(w\ge0\), \(X(w)-w\le H X(w)^2\) by the product bound, and \(X(w)\le 1.2w\) for 5 or \(1.05w\) for 7 in the range \(w\le M\). This uses \(X(w)\le z_*\). At \(w\le0\), \(X(w)-w\le H w^2\), since \(P(y)\le y\exp(Hy)\) for \(y\ge0\).

These four scalar inequalities suffice. The second row is used only for \(x\ge0\).

| Degree | Lower bound |
|---|---|
| 5 | \(G(x)\ge \dfrac{.18}{1+.55x}(x+Cx^2-Y(x))\) for \(x\ge0\) |
| 5 | \(Y(qx)\ge \dfrac{.30}{1+.50x}(x+Cx^2)\) for \(x\ge0\) |
| 5 | \(G(x)\ge .06(x-Y(x))\) |
| 7 | \(G(x)\ge .04(x+Cx^2-Y(x))\) |

For \(x<0\) the first row holds with multiplier \(.18\) and the last two hold unchanged. Indeed \(e(u)=X(u)-u\) for \(u\ge0\) satisfies \(e(u)\ge H u^2,\ e(qu)\le q^2e(u)\) by the positive reciprocal product at zero and \(X(qu)\le qX(u)\). Thus \(G(x)\ge q(1-q)(x-Y(x))\) and \(x-Y(x)\ge Hx^2\).

For \(0\le x\le D\), each row follows from **one polynomial with nonnegative Bernstein coefficients**. Specifically set \(x=P(y)\), \(0\le y\le1\), write the desired lower bound on \(Y(qx)\) as \(J/W\), clearing only \(W=1+B x\) from its denominator. Check
\[
 qx W^D-J\prod_{j=1}^{D-1}(W+J/j)\ge0
\]
using the conversion \(\beta_i=\sum_{j\le i} c_j\binom ij/\binom dj\) for power coefficients \(c_j\) of a degree-\(d\) polynomial. This suffices by monotonicity of \(P\) on \([0,\infty)\). The four exact checks are in [estimates.py](estimates.py), function inverse_test, and checks.log. No root sampling enters the proof.

**Degree 7.** Summation gives \(R(qT)\ge .16 R(T)+.04\sum_i F(x_i)\). By (1) with roots \(3,3,1,1\), the first slot alone forces \(\sum_i F(x_i)>140\), since \(p(3-w)\le w/20\). Also \(\sum_i F(x_i)\ge\sum_i x_i>.022 T\). For \(T\le5000\) use \(c(qT)\le c(1000)<3.2\), \(c(T)>0\), contradicting (3). For \(T\ge5000\) use
\[
 R(qT)>.16\cdot4+.04\cdot.022T>c(qT)+1.55,
\]
because \(c(5000)>4\) and \(q c'(qT)\le q/p'(10)<.04\cdot.022\).

**Degree 5, \(T\ge1500\).** If \(x_n\le0\), row three gives
\[
 R(qT)>.29 c(T)+.06\cdot.037 T>c(qT)+1.
\]
If \(x_n>0\), concavity gives \(Y(qx)\ge Y(5q)x/5>.12x\) on \(0<x\le5\). Then \(R(qT)>.12\cdot.037 T>c(qT)+1.55\). In both comparisons use \(c(1500)>5.27,\ 3.7<c(525)<3.77,\ q c'(qT)\le q/p'(8.7)<.06\cdot.037\).

**Degree 5, \(T\le1500\).** Put \(r=x_4>0\), and apply (1) with roots \(3,1,1,1\) on the four largest entries. This yields
\[
 \sum_{i\ge4} F(x_i)>20+10.5r .
\]
Indeed after cancelling the first three \(F\)'s, the fourth is positive, \((3-X_3(5v))/v\ge20\) by the product at 3 and \((1-X_1(vx))/v\ge3.5x\) for the other three by the product at 1 and displacement below \(1/4\), using \(4/f(1/4)>3.5\). If \(x_n>0\), row two gives \(R(qT)>.30(20+10.5r)/(1+.50r)\ge6\), contradicting (3).

If \(x_n\le0\), put \(\alpha=.18/(1+.55r)\). Row one gives \(G(x_i)\ge\alpha(F(x_i)-Y(x_i))\) for \(i\ge4\). The other \(G\)'s are nonnegative by concavity, and \(Y(x_1)=1,\ Y(x_2),Y(x_3)>0\). Keeping the first \(G\) gives
\[
 \begin{aligned}
 R(qT)&>q(c(T)-1)+Y(5q)+\alpha(21-c(T)+10.5r)\\
       &>c(qT)+1 .
 \end{aligned}
\]
Here \(q c(T)-c(qT)\) is nonincreasing by concavity and \(c(1500)<5.3,\ Y(5q)>.60\). The last summand is at least \(.18\cdot15.7\) since \(10.5>.55\cdot15.7\). The lower comparison at \(T=1500\) is \( .35\cdot4.27+.60+.18\cdot15.7>3.77+1\). This contradicts (3) and finishes the coverage proof.


## 6. The missed directions

For every interval \([L,U]\) in the table take \(b_i=v\) for **all** \(n\) tail positions. The same \(v\) works throughout that row. The vectors determine real lines, with no restriction on the sign of \(t\).

| \(D\) | \(L\) | \(U\) | \(v\) |
|---|---:|---:|---:|
| 5 | 27 | 27 | .0056 |
| 5 | 28 | 33 | .004 |
| 5 | 34 | 48 | .0013 |
| 5 | 49 | 53 | .0008 |
| 5 | 54 | 54 | .000715 |
| 7 | 56 | 75 | .0005 |
| 7 | 76 | 78 | .0003125 |
| 7 | 79 | 79 | .0003 |

I check all possible first coordinates. In each table row \(Dv<M\). The functions \(X_k\) account for all real inverse values in this small input range.

### First coordinate in a bounded gap

Here \(0<|t|\le M_0<.152\). Write the first coordinate as \(k+\delta\) using an incident root, so \(|\delta|<.7\) and \(|t|\le2|\delta|\). For the first bound each critical point is in the middle four tenths of its gap. The second follows from the root product by bounding all absolute factors by \(1+.7/|k-j|\) for an inner root. At an outer root all factors are at most 1.

Tail shifts from roots for arguments \(-vt\) are bounded by \(E v|t|\), \(E=8\) for 5 and \(E=25\) for 7. At root 0 use \(1.05v|t|\). These follow by evaluating the product at the claimed displacement, using \(1-2H|\delta|\) for the factor after the linear part. If the total of all starting roots differs from \(D\), the absolute sum of displacements is \(<.7+nEv\cdot.152<1\). If the total is \(D\), at most \(D\) tail slots start at nonzero roots. The entire tail shift has modulus \(\le (1.05n+DE)v|t|<|t|/2\), too small to cancel the first. These scalar bounds use \(nv<.16\) for 5 and \(nv<.04\) for 7.

### First coordinate on the right exterior

Necessarily \(0<w=vt\le D\), since a tail coordinate cannot go below \(-1\). Put \(y=Y(w)\in(0,1]\). If every tail coordinate is the left ray \(-y\), we have negative defect exactly when
\[
 v p(D+n y)>P(y).
\]
This holds throughout \([0,1]\) at \(n=L\) in each row by the Bernstein check in [certificate.py](certificate.py), hence for all \(n\) in that row. Otherwise at least one tail slot is \(x\in(k,k+1)\), \(k=1,3,\ldots,D-2\), \(w=-p(x)>0\). The other slots are at least \(-y\), so positive defect follows from
\[
 z=D-x+(U-1)Y(w)<Z(w/v).
\]
The function exterior in [certificate.py](certificate.py) proves this by subdivision on the full closed gap, excluding only the zeros \(w=0\) from the sign claim. On each interval \([a,b]\), the Bernstein coefficients enclose \(w\) between \(w_-\) and \(w_+\), taking \(w_-\ge0\). Bisection gives a rational upper bound \(Y_+\) at \(w_+\). For \(z_+=D-a+(U-1)Y_+\), check \(z_+\le D-1\) or \(v p(z_+)<w_-\) on the increasing exterior. Near zero, a cutoff \(\varepsilon>0\) with \(vP((U-1)\varepsilon)<\varepsilon\) proves \((U-1)Y(w)\le(U-1)w<Y(w/v)\) on \(0<w\le\varepsilon\), since \(P(u)/u\) increases. This proves the inequality also on intervals reaching a gap endpoint. All intervals passed, see certificate.log.

### First coordinate on the left exterior

Write it as \(-s\), \(0<s\le1\), so \(t=-P(s)\), \(w=vP(s)\le vDs\), \(z=X(w)\). Let \(J\) be the total of the \(n\) starting tail roots. Use \(\delta_j=j-X_j(w)\) at odd \(j\) and \(d_j=X_j(w)-j\) at positive even \(j\). The defect is
\[
 -s+J-D+n z-\sum_i L_{k_i}(z).
\]
The bounds below follow from the root products, with endpoint checks in functions last_root and left of [certificate.py](certificate.py). All endpoint inverse enclosures are directed rational bisections.

For \(D=5\), \(w\le.028\), \(z\le1.2w\), \(\delta_1<1/8,\ \delta_3<.16,\ d_2<1/4,\ d_4=Y(w)\le w\). The three products after their linear terms at \(1,3,2\), respectively, are
\[
 f(u)=(1-u^2)(1+u/2)(1+u/3),\quad f(-u),\quad (1-u^2)(1-u^2/4)
\]
for the corresponding positive displacement \(u\). In particular \(\delta_3\ge\delta_1\) and \(d_2\ge6w\).

* If \(J\le4\), the increment of the tail sum is at most \(Uz+2d_2<2\), tested at \(s=1\). To cover every \(s\), observe that \((Uz+2d_2)/s\) is nondecreasing by the product formulas and monotonicity of \(P(s)/s\). Thus the increment is \(<2s\le1+s\), as required.
* If \(J=5\), at least one root is odd and at most two are 2. Thus the increment is at most \((U-3)z+2d_2-\delta_1\). Dividing by \(s\) gives a nondecreasing quantity. Indeed \(z/w,d_2/w\) increase and \(\delta_1/w\) decreases by the displayed products. The resulting combination is positive, and \(w/s\) increases. At \(s=1\) the bound is \(<1\).
* If \(J\ge6\), \(L_j(z)\le jL_1(z)\) for every \(j\) since \(3.5w\le\delta_1\le4w,\ \delta_3<5w\) by \(f(-.16)>4/5\), and \(L_1(z)<1\). Hence the defect is bounded below by \(1-s+(L-6)z-6\delta_1\). This function decreases because \(dz/dw\le6/5,\ d\delta_1/dw\ge3,\ P'(s)\le137/12\) and \(\max(0,(6/5)(L-6)-18)\,v\,137/12<1\). Its value at \(s=1\) is strictly positive in every row.

For \(D=7\), \(w\le.0035\), \(z\le1.05w\) and all displacements are \(<1/8\). The paired products give \(d_2,d_4\le20w,\ 3w\le\delta_1\le6w,\ \delta_3\le21w,\ \delta_5\le8w\), and \(d_6=Y(w)\le w\). The product at 1 for the upper bound on \(\delta_1\) uses \((1-u^2)(1+u/2)\ge1\) for \(0\le u\le1/8\). For the lower bound on \(\delta_1\), \(\prod_{r=2}^5(1+u/r)<2\).

* If \(J\le7\), the tail increment is at most \(nz+60w<s\) using \(7(1.05\cdot.04+60\cdot.0005)<1\).
* If \(J\ge9\), \(L_j(z)\le8jw\) yields defect at least \(-8+9(1-8w)>0\).
* For \(J=8\), let \(r\in\{0,1,2\}\) count roots 3. All other roots satisfy \(L_j(z)\le jL_1(z)\). Thus the defect is at least \(1-s+(L-8+2r)z-r\delta_3-(8-3r)\delta_1\). This decreases since \(dz/dw\le1.1,\ P'(s)\le363/20,\ 1.1Uv\,363/20<1\). All three values at \(s=1\) are strictly positive in each row.

Both bounds on \(dz/dw\) follow from \(p'(z)\ge1-2Hz\). The bound on \(d\delta_1/dw\) follows by differentiating its product at 1. The endpoint \(s=1\) was included, completing exclusion on the closed simplex.

## 7. Reproduction

Run sequentially in this directory.

```sh
nice -n 15 python3 -IBS estimates.py
nice -n 15 python3 -IBS branchcheck.py
nice -n 15 python3 -IBS certificate.py
nice -n 15 python3 -IBS ../ref-odd15/constants.py
```

Combined final replay, scalar and polynomial checks, shifted products, missed-line certificates, earlier constants replay, environment and input hashes. Local native macOS 26.6.2 arm64, Python 3.14.4, one process at a time, standard library. The proofs use only integers and rational numbers in all three verifiers. The preliminary floating-point searches are exploratory and are not dependencies. Earlier development logs include a failed check of a missing constant term in the sparse polynomial representation. The corrected verifier treats an absent coefficient as zero. The initial float search also omitted the test with roots 2, 2, 1, so its apparent candidates at 25 and 26 are excluded in §4. No network, publication or formal proof assistant.

## 8. Audit of the earlier argument and proposed edits

I found no material flaw in [LOWER.md](../ref-odd15/LOWER.md) §§1 and 3–6 for \(n\ge3\), odd \(D\ge9\). The exact windows close at the correct capacities. In particular \((D-1)/2>s/(D-s+1)\) holds exactly when \(s<D-1\), which explains the exceptional row at 5. For \(D\ge9\), \(s+2\le D-1\), and the ratio limits in the support-two argument have the asserted signs. The proof in §2 above works with any \(D\ge3,\ n\ge3\) for the support-two step alone. It avoids this last inequality, useful already at 7.

For the dominant case I checked the signs of both root tests, the bounds on central capacity from \(g''\le-8,\ g'(1/2)=2/D\), and the two growth estimates on \(e(qv)\). For positive arguments use the nonnegative reciprocal product, for negative arguments use \(P(y)-y\) with its positive terms starting at degree two. In the 11 and 9 arguments the allocations at \(t=-D\) use the correct incident sides. At 11 a positive coefficient at root 6 moves left with one unpaired factor \(1-z/6\). At 9 the two unpaired factors at root 3 have logarithms bounded above by \((1/4+1/5)z\). The exceptional two large negative slots in §6 never exceed the allowed left exterior input. Replaying all scalar checks passed.

Suggested local changes for the \(n\ge3\) statement are to specify the **closed** domain for the degree-5 and degree-7 extensions, keep “one common barycentric denominator”, and replace the old support-two endgame by §2. In §3 of LOWER.md, add \(p'(\xi)/p(\xi)\ge2H-H/(1-\xi)>0\) to justify inverse selection at \(\xi=1/(2H)\). In §5 an explicit \(M_0\ge1/(4H)\) suffices for the stated anchor range. For an alternative quick proof that all root-1 derivatives are positive throughout the original dominant case, the left test at \(D-1\) in §3 above gives \(\sum b_i<(2+2X(M))/D\) in the present sign convention. If one insists on interior witnesses in that earlier argument, take the non-strict version at \(t=-D\). No source files were changed.

