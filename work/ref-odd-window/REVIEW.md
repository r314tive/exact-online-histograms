# Independent audit of the odd-degree windows on the closed simplex

**Вывод.** При \(n\ge3\) нижняя граница \(Q_0=n+D+1\) недостижима ровно при \(27\le n\le54\) для \(D=5\) и \(56\le n\le79\) для \(D=7\). Для всех нечётных \(D\ge9\) она достижима. Порог 9 точен для общего утверждения по этим размерностям. Речь об одном общем знаменателе всех барицентрических координат. Достижимость \(Q_0+1\) в исключениях проверяется отдельно.

No substantive defect in [the D=5,7 argument](../ref-odd7/REVIEW.md) or [the D≥9 argument](../ref-odd15/LOWER.md) for \(n\ge3\). A minor correction in the first report, §8, concerns the upper bound at degree 11. At root 6 the unpaired factors in \(p(6-z)\) are **both** \(1-z/5\) and \(1-z/6\). They only decrease the magnitude. Sections 1–3 below give an alternative proof for all odd \(D\ge9\) without the separate dominant-direction analyses for 9, 11 and ≥13. Sections 4–5 check both sides of the finite windows. The plane and the next denominator are outside this review.

## 1. Reduction and non-dominant directions

At \(Q<Q_0\) the number of interior integer compositions is at most \(\binom{n+D-1}n<N=\binom{n+D}n-n-1\). At \(Q_0\), use \(x_i=Q_0q_i-1\) over all \(m=n+1\) barycentric coordinates. Thus \(x_i\ge-1\), \(\sum x_i=D\), and exactly \(m\) nonnegative integer tuples of sum \(D\) are omitted. The cardinal polynomials \(\prod_i\binom{x_i}{\alpha_i}\) for the full grid form a basis, since evaluation is the identity and the dimensions agree. The omitted ones therefore form a basis of the vanishing space. We need its common zeros to be exactly the selected nodes and its nonzero evaluation vectors to meet every real line. Indeed projection along a missed line gives \(m-1\) equations, while every linear map to \(m-1\) components kills some line.

In the possible counterexample dimensions \(n\ge27\), all omissions must be pure. A mixed omission supported only on omitted pure indices misses the line with all these pure values nonzero and its own value zero. If \(r\) pure nodes are retained, the \(r\) mixed omissions must cover each pair of retained indices by a tuple supported on this pair, or the whole connecting segment is a common zero set. Thus \(r\le3\). For \(r=1\), set the retained index to \(-1\) and another index used by the mixed omission to 0. For \(r=2\), set one retained index used by the other mixed omission to 0 and the second retained index to \(-1\). For \(r=3\) use \((-1,0,0)\) on those three. Distribute \(D+1\) among the unused slots as integers from 0 to \(D-1\), possible since \((n-2)(D-1)\ge D+1\). This is an extra common zero on the boundary.

For pure omissions the basis, up to scale, consists of
\[
 p(x_i),\qquad p(x)=\prod_{j=0}^{D-1}(x-j)/(D-1)!,\qquad P(y)=-p(-y).
\]
The common zeros are precisely the retained nodes. Normalize a putative missed line to \(a=(1,-b_1,\ldots,-b_n)\), \(\rho=\max |b_i|\le1\). This includes zeros in any positions after permutation. The zero vector itself is not a projective direction. A single supported slot is attained at a pure omitted node. A witness solves \(p(x_i)=ta_i\) with \(t\ne0,\ x_i\ge-1\) and defect \(\sum_i x_i-D=0\).

Write \(K=(D-1)/2\), \(C_i=\binom{D-1}i,\ B_i=(-1)^i C_i\), \(H=\sum_{j=1}^{D-1}1/j\), \(M_i=\max_{[i,i+1]}|p|\) attained at \(A_i\). Put \(M=M_{K-1}=M_K,\ M_{-1}=D\). Rolle, reflection and \(|p(x+1)/p(x)|=(x+1)/(D-1-x)\) give a unique extremum in each gap and \(D>M_0>\cdots>M_{K-1}\). The inverse through a root \(k\) is \(X_k\), with derivative \(B_k\) at zero. Write \(X=X_0,\ Y(u)=-X(-u)\), the inverse of \(P\) on \([-A_0,\infty)\), and \(Z(t)=D-1+Y(t)\) on the right exterior for \(t\ge0\). The inverse \(Y\) is increasing and concave by Rolle applied to \(P'\), including the critical endpoint by continuity.

For \(\rho\ge M/D\), take \(|a_2|=\rho\) and choose \(0\le i<K,\ j\in\{K-1,K\}\) with
\[
 M/M_{i-1}\le\rho\le M/M_i,\qquad
 (-1)^{j-i}=-\operatorname{sgn} a_2.
\]
At roots \((i,j,r_3,\ldots,r_m)\) with residual sum \(s=D-i-j\), traverse in turn each distinguished upper gap, returning all stationary branches to their starting roots. The other distinguished slot uses its lower gap, of capacity at least \(\rho M_i\) or \(M/\rho\) respectively. Every residual input has modulus at most \(M\), including ties. Zero coefficients stay fixed. A left exterior input of \(-D\) gives \(-1\), allowed. The sum defect ends at \(+1\) in each traversal with opposite initial signs of \(t\), so missing the line forces
\[
 (-1)^i(C_i-\rho C_j)+\sum_{\ell=3}^m B_{r_\ell}a_\ell=0.
\]
Here \(2\le s\le K+2\). For \(s<D-1\), assigning \((r,s-r)\) to any two residual slots at \(r=0,1,2\) gives two difference rows of absolute entries \((D,\binom Ds)\), \((\binom D2,\binom D{s-1})\). Their ratios differ exactly because \(s<D-1\). All residual coefficients vanish. Two supported slots suffice for a solution, using \((-u,-1+u)\) for positive ratio and \((-u,u)\) for negative ratio of magnitude below one as \(0<u<1\). The signed ratios have endpoint limits \(+\infty,0\) and \(-1,0\), respectively. Two other slots supply \(D+1\) or \(D\) as integral roots. Ratio \(-1\) uses \((u,D-1-u,1,0,\ldots)\).

Only \(D=5,i=0,j=1,s=4\) remains. Reflection of \(B_r\) forces any two residual coefficients to sum to zero. Three or more residual slots give all zeros. A nonzero pair gives \(a=(1,1/4,a_3,-a_3)\) up to permutation with \(0<a_3\le1/4\). Traverse the first upper gap at \((0,3,0,2)\). The derivative is \(-5a_3\), the terminal defect \(+1\), and \(M_0/4<M\). This also realizes the line.

## 2. Conditions shared by all dominant cases

Suppose \(0<\rho<M/D\). Define \(\sigma=\sum b_i,\ R_-=\sum X(Db_i),\ R(t)=\sum Y(tb_i),\ c(t)=Z(t)-D\). On the left exterior let \(t\) run from 0 to \(-D\). All stationary inverse branches exist, even for signed coefficients. Putting one stationary root at \(D-1\) and the others at zero gives negative defect throughout. Putting roots \(k_i\) of sum \(D+1\) gives positive defect throughout. Hence
\[
 D\sigma\le R_-<2+2X(M),\qquad
 R_->\sum_i [X(Db_i)+k_i-X_{k_i}(Db_i)].                         \tag{1}
\]
Strict signs use the closed simplex. The first estimate uses \(X(w)\ge w\) and \(X_{D-1}(w)=D-1-X(-w)\).

Use upper bounds \(\rho<\mu,\ X(M)<z_*\) and lower bounds \(\sigma>h\) as follows.
 
| \(D\) | \(\mu\) | \(z_*\) | \(h\) |
|---|---|---|---|
| 5 | .012 | .07 | .037 |
| 7 | .0025 | .019 | .022 |
| ≥9 | \(.34/(D C_K)\) | \(.35/C_K\) | \(4/[11(DH+1)]\) |

All decimals represent rationals. The first two bounds are checked in [coverage.py](coverage.py) for 5 and 7 using log tangents between fixed rational cuts. For \(D\ge9\), \(g(z)=\log|p(K+z)|\) has \(g'(1/2)=2/D,\ g''\le-8\), giving
\[
 M C_K\le\frac12\prod_{j=1}^K(1-1/(4j^2))\exp(1/(4D^2))<.34.
\]
The right side decreases and \(H/C_K<.04\) from degree 9. Thus \(p(z_*)\ge z_*(1-Hz_*)>.34/C_K\) and \(z_*\) is on the increasing branch, since \(z_*<1/(2H)\) implies \(p'(z_*)/p(z_*)\ge 1/z_*-H/(1-z_*)>0\).

On the right exterior the all-zero stationary roots give negative defect. Placing any one root at 1 gives positive defect for \(t>0\), as its initial derivative is \(1-\sigma+Db_i>0\) by (1). On their respective domains,
\[
 c(t)<R(t),\qquad R(t)<c(t)+X_1(-t b_i)+Y(t b_i).                 \tag{2}
\]
In particular \(R(t)\le t\sigma\). In degrees 5 and 7 first use \(t=p(D+.45)\) with \(t\mu<M_0\), giving \(\sigma>3\mu\). For \(D\ge9\) use \(t=p(D+1/H_D)\) with \(H_D=H+1/D\). Then \(t\le eD<11D/4,\ t\mu<1/(4H)\le M_0\), so \(\sigma>h>20\mu\). The lower bound on \(M_0\) follows by testing \(1/(2H)\).

Sort \(b_i\) in decreasing order, write \(v=b_1>0,\ T=D/v,\ u_i=T b_i\), so \(u_1=D\). Necessarily \(u_n>-M_0\). Otherwise the last stationary roots 0 and 1 coalesce at \(M_0/(-b_n)\le T\), contradicting both strict signs in (2). All other stationary zero branches are available until that time by the ordering. Thus the lower test is available up to and including \(T\). Testing \(p(5.6)\) or \(p(7.5)\) now gives \(\sigma>h\) also for 5 and 7. We have
\[
 R(T)>c(T),\qquad \sum_i u_i>hT .
\]
When \(u_n<M_0\), the upper test at \(qT\) with the last root at 1 satisfies
\[
 R(qT)<c(qT)+L,\qquad
 L=1\text{ if }u_n\le0,\quad L=1.55\text{ otherwise},              \tag{3}
\]
for \(q=.35,.20,1/D\) in degrees 5, 7, ≥9 respectively. For 5 and 7 check \(qM_0<M_1,\ A_1+qM_0<1.55\). In larger degrees \(M_1\ge M_0/(D-1)\), \(A_1<1.5\) by the log derivative, and \(M_0\le1/4\). The case \(u_n=0\) is included literally.

## 3. Short alternative for all odd degrees ≥9

Write \(C=C_K\) for this section.

**A small or signed last entry.** Suppose \(u_n<M_0\). Put \(q=1/D,\ \alpha=q(1-q)/(2H)\). For \(-M_0\le x\le D\),
\[
 Y(qx)\ge(q-\alpha)Y(x)+\alpha x.                                \tag{4}
\]
For \(x\ge0\), put \(y=Y(x)\). The positive coefficients of \(P\) give
\(qP(y)-P(qy)\ge q(1-q)(P(y)-y)\). Since \(Y(qx)\le Y(1)\), convexity bounds the same left side by \(P'(Y(1))(Y(qx)-qy)\). We have \(P(1/H)<1\) by a direct check at 9 and \(e/H<1\) thereafter. Hence \(P'(Y(1))=1/Y(1)+\sum_{j=1}^{D-1}1/(Y(1)+j)\le2H\). For \(x=-s<0\), set \(e_0(s)=X(s)-s\). The positive reciprocal product at zero and \(X(qs)\le qX(s)\) give \(e_0(qs)\le q^2e_0(s)\). Thus \(Y(qx)-qY(x)\ge q(1-q)(x-Y(x))\).

By summation it suffices to prove
\[
 (q-\alpha)c(T)+\alpha hT>c(qT)+1.55.
\]
Let \(T_0=D/\mu\) and \(B=4(q-\alpha)\) at 9, \(B=0\) for larger degrees. We have \(B<.55\), so \(c(qT)+1.55-B\) is concave in \(T\) with positive intercept. Its ratio to \(T\) decreases. It therefore suffices to check \((q-\alpha)c(T_0)\ge B\) and \(\alpha hT_0>c(qT_0)+1.55-B\). At 9, \(p(13)<T_0,\ qT_0<p(12)\), and \(4(q-\alpha)+\alpha hT_0>4.55\). For \(D\ge11\),
\[
 c(qT_0)<D-1,\qquad \alpha hT_0>D+1,
\]
by \(p(2D-1)=D\binom{2D-1}D>qT_0\) and the growth checks below. This contradicts (3).

**All rescaled entries at least \(M_0\).** Let \(d=Y(M_0)<A_0,\ \tau=M_0/b_n\le T\). Put the last stationary root at \(D-2\). It reaches \(D-1-A_0\) at \(\tau\), while the initial defect \(D-3>0\) forces
\[
 nd\le R(\tau)<Z(\tau)-1-A_0+d<Z(T)-1 .
\]
Since \(nv\ge\sigma>h\), it follows that
\[
 1+nd<Z(T),\qquad T<nD/h.                                        \tag{5}
\]

Now take \(k\) the largest odd integer at most \(K\). For any \(z=X(Db_i)>0\) put \(w=k-X_k(p(z))\in(0,1)\). Pairing factors at \(k\) leaves at most two unpaired factors on the right, with reciprocal distances summing to at most \(1/4+1/5\). Therefore
\[
 .98z<p(z)\le(w/C_k)(1-w^2)e^{.45w}<1.06w/C_k,\qquad C_k\ge.8C .
\]
Place roots on the largest entries in (1). Use \((3,3,3,1)\) for 9. For ≥11 use two copies of \(k\) and \(D+1-2k\) ones, at most six slots in total. If \(r\) slots were used, the unassigned terms of \(R_-\) are at most \((n-r)z_r\), where \(z_r=X(Db_r)\). Each slot assigned \(k\) demands displacement greater than \(.98\cdot.8 C z_r/1.06\) after canceling the assigned zero-root terms. Thus \(n>159\) at 9, and \(n>1.4 C\) thereafter.

At 9, \(P(3/32)<p(.3)\) gives \(d>3/32\) and \(p(16)>160D/h\). For ≥11, \(P(.19/H)<1/(4H)\le M_0\) gives \(d>.19/H\). At \(n_0=1.4C\) we have \(1+.19n_0/H>2D-1\) and \(p(2D-1)>n_0D/h\). Since \(p(1+nd)/n\) increases once \(1+nd\ge D\) by canceling the factor at root 1, both cases contradict (5).

The uniform base comparisons are rational in [coverage.py](coverage.py). Under \(D\mapsto D+2\), the multipliers for \(H,D,C,\binom{2D-1}D\) lie respectively below 1.1, below 1.25, in \([3.6,4)\), and above 14. The last multiplier is \(4(2D+1)(2D+3)/((D+1)(D+2))\). Thus \(1/h\) grows by at most 1.375, while \(\alpha h T_0\) is proportional to \((D-1)C/(H(DH+1))\) and grows faster than \(D+1\). These comparisons propagate every displayed base inequality. This argument uses no plane certificate.

## 4. Why all other dimensions work for degrees 5 and 7

For a positive \(b_i\) write \(z_i=X(Db_i)\) and \(L_j(z)=z+j-X_j(p(z))\). For odd \(j\), \(L_j(z)-z\) is increasing. Only positive slots contribute positively to \(R_-\).

**Small \(n\), degree 7.** Put \(w_j=j-X_j(p(z))\) for \(j=1,3\). Direct polynomial checks give \(6p(1-w)\le w(1+1.3w)\), \(20p(3-w)\le w(1-w^2)\) for \(0\le w\le1\). Since \(p(z)\ge z(1-Hz)\) and \(z<.019\), we have \(w_1\ge6z-61.5z^2\) by splitting at \(6z\), and \(w_3>19z\), then \(w_3\ge20z-49z^2+19^3z^3\). Consequently \(2L_3(z)+2L_1(z)>55z\) since \(110.5^2<2\cdot19^3\). Apply (1) with \((3,3,1,1)\) on the top four slots and subtract \(\sum_{i=1}^4(z_i-z_4)\) from both sides. The left side is at most \(nz_4\) and the right side exceeds \(55z_4\), so \(n\ge56\).

**Small \(n\), degree 5.** Comparing \(p(z)\) with \(p(1-Az)\) for \(A=3,10/3\) gives \(L_1(z)>4z\) through .07 and \(L_1(z)>(13/3)z\) through .036. With only four or five positive slots, placing \((1,1,1,3)\) on the largest four already contradicts (1). Otherwise place six ones on the top six. For \(n\le26\) the subtraction at \(z_6\) forces \(z_6>.036\). Put roots 2 on slots 1 and 2, root 1 on slot 6, all others zero. At \(t=0\) the defect is zero with derivative \(1-\sigma-5(b_1+b_2)+5b_6>0\), hence negative on the path to \(-D\). Pairing at 2 gives \(-L_2(z)\ge6p(z)-z>4z\). Thus
\[
 1>R_--L_1(z_6)-L_2(z_1)-L_2(z_2)>28z_6>1,
\]
where the middle inequality uses the six-ones test. This rules out dimensions 25 and 26 as well as all smaller ones.

**Large \(n\), \(u_n\ge M_0\).** With \(d,\tau\) as in §3 put \(z=Z(\tau),\ z_0=1+A_0+(n-1)d\), and \(k=(D-M_0)/(1-d)\). We have \(z>z_0\). Sum the upper secant bound \(P(y)\le M_0+k(y-d)\) on \([d,1]\) at \(y=Y(\tau b_i)\). The last-root \(D-2\) test gives
\[
 \sigma<\frac{nM_0+k(z-z_0)}{p(z)}
 \le\frac{nM_0}{p(z_0)}<h .
\]
Indeed \(z_0>D\), \(p'(z_0)/p(z_0)\ge D/(z_0-K)>D/(nd)\) and \(D M_0/d>k\). The tangent bound to convex \(p\) gives the middle comparison, and the same log derivative shows the last ratio decreases in \(n\). The base dimensions are 55 and 80. The inequality \(z_0-K<nd\) holds since \(A_0<1,\ K\ge2\). Independent rational bounds for \((A_0,d,M_0)\) used there are \((>.355,>.119,<.1514)\) and \((>.321,>.1039,<.1332)\).

**Small or signed last entry \(u_n<M_0\), any \(n\).** Put \(F(x)=X(vx)/v,\ G(x)=Y(qx)-qY(x)\) for \(-M_0<x\le D\). Then \(Y(x)\le x\le F(x)\le W(x)=x+cx^2\) with \(c=.036,.007\) respectively. For \(w\ge0\), \(X(w)-w\le H X(w)^2\) and \(X(w)\le w/(1-Hz_*)\) through \(M\). For \(w<0\), \(X(w)-w\le H w^2\) follows from \(P(y)\le y\exp(Hy)\) at \(y=Y(-w)\).

The independent polynomial checks use the following bounds.
\[
\begin{array}{ll}
 D=5& G(x)\ge .18(W(x)-Y(x))/(1+.55\max(x,0)),\\
    & Y(qx)\ge .30 W(x)/(1+.50x)\quad(x\ge0),\\
    & G(x)\ge .06(x-Y(x)),\\
 D=7& G(x)\ge .04(W(x)-Y(x)).
\end{array}
\]
For \(x<0\), use the negative-input bound in (4) and \(x-Y(x)\ge H x^2\) by the reciprocal product. For \(x\ge0\), write \(x=P(y)\), \(0\le y\le1\). If the target lower bound on \(Y(qx)\) is \(J/W_0\), with denominator \(W_0=1+B x\), the nonnegative polynomial required is \(f(y)=W_0^D(qx-P(J/W_0))\) of degree at most \(m=2D^2\). The target is nonnegative. The verifier evaluates \((1+t)^m f(t/(1+t))\) at \(0,\ldots,m\), reconstructs its power coefficients by Newton forward differences, checks them all nonnegative and tests an extra value and the endpoint \(y=1\). This differs in implementation from the [original verifier](../ref-odd7/estimates.py) and checks the same polynomial inequalities.

For 7, (1) with \((3,3,1,1)\) gives \(\sum F(u_i)>140\) from the first displacement alone. Then \(R(qT)\ge.16R(T)+.04\sum F(u_i)\). For \(T\le5000\) this exceeds \(c(1000)+1.55\) since \(c(1000)<3.2\). For \(T\ge5000\) use \(R(T)>4,\ \sum F(u_i)>.022T\), and \(q c'(qT)\le q/p'(10)<.04\cdot.022\). Both contradict (3).

For 5 and \(T\ge1500\), \(u_n\le0\) gives \(R(qT)>.29c(T)+.06hT\). If \(u_n>0\), concavity and \(Y(5q)>.60\) give \(R(qT)>.12hT\). Both exceed (3) at 1500 and thereafter by \(q c'(qT)\le q/p'(8.7)<.06h\), \(c(1500)>5.27,\ 3.7<c(525)<3.77\).

For 5 and \(T\le1500\), put \(r=u_4>0\). Roots \((3,1,1,1)\) on the largest slots give \(\sum_{i\ge4}F(u_i)>20+10.5r\) by (1). Indeed the first displacement at 3 is at least \(4p(z_1)=20v\) by the paired products, and each other displacement is at least \(3.5v r\) by the checked bound on \(p(1-w)\) up to \(w=1/4\). For \(u_n>0\) the second polynomial bound yields \(R(qT)>.30(20+10.5r)/(1+.50r)\ge6\). Otherwise set \(\beta=.18/(1+.55r)\) and keep the first \(G(u_1)\) and those for \(i\ge4\), using concavity to discard slots 2 and 3. This gives
\[
 R(qT)>q(c(T)-1)+Y(5q)+\beta(21-c(T)+10.5r)>c(qT)+1 .
\]
Here \(q c(T)-c(qT)\) decreases, \(c(1500)<5.3\), and \(\beta(15.7+10.5r)\ge.18\cdot15.7\). The comparison reduces to \(.35\cdot4.27+.60+.18\cdot15.7>4.77\). This finishes the coverage proof.

## 5. Independent missed-line certificate, including the boundary

[windows.py](windows.py) tests the proposed equal-tail lines \((1,-v,\ldots,-v)\) using the following rational inputs. It does not import the source verifiers.

| \(D\) | \(n=L,\ldots,U\) | \(v\) |
|---|---|---|
| 5 | 27 | \(7/1250\) |
| 5 | 28–33 | \(1/250\) |
| 5 | 34–48 | \(13/10000\) |
| 5 | 49–53 | \(1/1250\) |
| 5 | 54 | \(143/200000\) |
| 7 | 56–75 | \(1/2000\) |
| 7 | 76–78 | \(1/3200\) |
| 7 | 79 | \(3/10000\) |

All decisions use integers or fractions. The inverse enclosures are adjacent multiples of \(2^{-36}\) with exact bisection and monotonicity checks. A failure to resolve a strict comparison causes subdivision or an error. Initial roots with parameter zero are not witnesses.

**Bounded first coordinate.** In \([0,D-1]\) take its *nearest* root \(j\), distance \(s\le1/2\). The root product gives \(|t|\le2s\), and \(|t|\le M_0\le1/4\). For \(|w|\le v/4\) each tail inverse differs from its root by at most \(1.05|w|\) at zero and \(E|w|\) elsewhere, \(E=8,25\) respectively. The verifier checks the shifted products on radii .02 and .01. If the total starting root sum differs from \(D\), displacements have total absolute value at most \(1/2+UEv/4<1\). If it equals \(D\), at most \(D\) tail slots are nonzero roots and \(2(1.05U+DE)v<1\) excludes cancellation. This removes any need to localize the first critical point.

**Left exterior.** The first coordinate is \(-s\) with \(0<s\le1,\ w=vP(s)\). All \(D\) tail roots of \(p(x)=w\) are isolated around \(k=0,\ldots,D-1\) within radii \(1/4,1/8\) respectively. The derivative signs at the two cuts and Rolle prove monotonicity. The image contains \([0,Dv]\). For total starting root sum \(J\ge D+3\), the sum of tail coordinates exceeds \(D+1\) since \((D+3)(1-\mathrm{radius})\ge D+1\). For \(J\le D+2\) the code enumerates all integer partitions of \(J\) with parts at most \(D-1\), padding by zeros. There are 38 or 90 partitions across these sums. On each dyadic interval of \(s\) take the larger endpoint shift for each slot to prove negative defect when \(J\le D\), and the smaller to prove positive defect when \(J>D\). Use \(n=U,L\) respectively because the zero-root shift is positive. For \(J=D,\ s\le1/8\) use \(P(s)/s\le8P(1/8)\) with the tiny-input bounds above. The checks include \(s=1\).

**Right exterior.** Now \(0<w=vt\le D\) since each tail is at least \(-1\) and \(M_0<D\). Every tail is either \(-Y(w)\) or in an odd bounded gap. In the first case with all tails on the left ray, negativity of the defect follows from \(v p(D+Ly)-P(y)>0\) on \(0\le y\le1\). The verifier proves this by the Sturm sequence, giving endpoint variations \((2,2)\) or \((3,3)\) and positive endpoint values.

Otherwise take one tail at \(x\) in an odd gap, \(w=-p(x)\). The other tails are at least \(-Y(w)\). Positivity follows by proving
\[
 Y(w/v)+x-1-(U-1)Y(w)>0 .
\]
On each subinterval \([a,b]\), the minimum of \(w\) occurs at an endpoint. Its upper bound uses the derivative sign on monotone pieces or the product of individual factor maxima around the critical point. Substitute the lower \(w\) into the first inverse, the upper \(w\) into the second and \(a\) for \(x\). For \(0<w\le1/1024\), \(vP((U-1)/1024)<1/1024\) and monotonicity of \(P(y)/y\) give \(Y(w/v)>(U-1)w\). This also covers intervals adjacent to parameter zero. No endpoint with nonzero parameter is lost.

**Checks immediately outside both windows.** For the same line at each lower edge, dropping one tail makes the left path with starting roots \((1,1,1,1,1,1)\) or \((3,3,1,1)\) change defect from \(+1\) to strictly negative at \(s=1\). For the same line at each upper edge, adding one tail makes the right path with one tail \(x=D-1-u\) and the others \(-Y(p(u))\) change defect from \(D-2\) to strictly negative at \(u=1/3\). The exact negative upper bounds are in windows-final.log. Thus the nearest neighbors admit actual nonzero-parameter witnesses even for the edge examples themselves.

## Reproduction and limits

Run sequentially from this directory on a standard Python installation.

~~~sh
nice -n 15 python3 -IBS coverage.py
nice -n 15 python3 -IBS windows.py
~~~

Both coverage and all 52 dimension-degree pairs passed. Local native macOS 26.6.2 arm64, Python 3.14.4, nice 15, one sequential process, standard library. See environment and input hashes. The first exploratory cut for the central degree-7 maximum failed to bracket the root. The final verifier explicitly checks opposite log-derivative signs at 3.530 and 3.532. Original replay matches the previous verification output byte for byte. Floating-point exploration files are not proof dependencies. No network or publication. This is a mathematical argument with exact arithmetic checks, without proof-assistant verification.
