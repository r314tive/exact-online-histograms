# Central gaps and a sufficient cutoff of 9

**Claim.** For every odd \(D\ge9\) and every \(n\ge2\), the minimum common barycentric denominator in the question is \(n+D+1\). This is an independently derived strengthening. It uses a finite certificate for \(m=n+1=3\) and a short version of the large-degree plane argument of [the earlier review](../ref-odd/REVIEW.md). I make no assertion of sharpness. All witnesses below are strictly interior.

Use the interpolation construction and normalization of [ODD.md, lines 3–12](../equations/ODD.md). Thus \(D=2K+1\), \(C_k=\binom{D-1}k\), \(B_k=(-1)^k C_k\), \(H=\sum_{j=1}^{D-1}1/j\). Permute and scale any candidate missed line so \(a_1=1\), \(1\ge\rho=|a_2|\ge |a_l|\) for \(l\ge3\). As usual \(M_k=\max_{[k,k+1]}|p|\), with \(M_{-1}=D\) denoting the left boundary capacity. The shift ratio in ODD.md line 27 and reflection give
\[
 D>M_0>\cdots>M_{K-1}=M_K=:M,\qquad M_k\ge M\quad(0\le k\le D-2).
\]
Indeed \(M_0\le1\). At a root either inverse branch exists through its full incident gap up to the unique extremum. At the two exterior ends use the monotone ray, respecting \(x>-1\).

## 1. One contiguous chain, all dimensions

Let \(\rho>M/D\). Choose \(0\le i\le K-1\) with
\[
                 M/M_{i-1}\le\rho\le M/M_i .
\]
These **exact** closed windows meet consecutively, ending at 1. Take \(j\) to be the unique one of \(K-1,K\) with \((-1)^{j-i}=-\operatorname{sgn} a_2\). Put \(s=D-i-j\), so \(2\le s\le K+2<D-1\). Start at roots \((i,j,r_3,\ldots,r_m)\) with arbitrary nonnegative residual allocation of sum \(s\).

Traverse the upper gap at \(i\). The second component enters its lower gap with required capacity \(\rho M_i\le M\), and the inputs of every remaining branch have modulus at most \(M\). Traverse instead the upper gap at \(j\). Now the first component enters its lower gap with required capacity \(M/\rho\le M_{i-1}\), strictly below \(D\) for \(i=0\). Every other input has modulus at most \(M\). This is why no restrictions on the residual allocation are needed. Both terminal defects are \(+1\), with opposite initial signs of \(t\). Absence of a witness forces
\[
  0=(-1)^i(C_i-\rho C_j)+\sum_{l\ge3}B_{r_l}a_l .                 \tag{1}
\]
Only derivatives at the initial simple roots were used. At tied capacities stationary branches follow the same inverse back. At coefficient zero they remain fixed.

If \(m\ge4\), put \((r,s-r)\) on any two residual slots, all others at zero. The three instances \(r=0,1,2\) force both coefficients to vanish. Indeed the two difference rows have absolute entries \((D,\binom Ds)\) and \((\binom D2,\binom D{s-1})\), with unequal ratios since \((D-1)/2>s/(D-s+1)\). This argument applies to every pair, without any assumed symmetry of their coefficients. Hence \(\rho=C_i/C_j\).

For \(i=j\), use the reflected point \((u,D-1-u,1,0,\ldots)\) with \(0<u<1\). Otherwise set \(x_3=s+2\le D-1\) and the rest zero. If \(i>0\), take \((x_1,x_2)=(i-1+u,j-1-u)\). The required signed ratio has constant sign and limiting magnitudes \(C_{i-1}/C_{j-1}<\rho<C_i/C_{j-2}\). If \(i=0\), use \((-u,j-2+u)\) with limiting magnitudes \(1/C_{j-2}>\rho\) and 0. This realizes the line.

For \(m=3\), (1) leaves only
\[
  a_3=(-1)^j(C_i-\rho C_j)/C_s,\qquad |a_3|\le\rho .              \tag{2}
\]
For the plane see §2. Sections 3–6 cover \(\rho\le M/D\) uniformly in \(m\).

## 2. Plane proof and independent finite certificate

The short exterior argument for \(m=3\) at [REVIEW.md line 90](../ref-odd/REVIEW.md) applies already at \(D\ge9\). Indeed \(p(D+1/(2H))\le D\exp((H+1/D)/(2H))<2D\), and \(p\) increases up to \(1/(2H)\) where its value is at least \(1/(4H)\). This covers \(\rho<1/(8DH)\).

[central.py](central.py) lines 103–114 enlarge each exact window outwards before intersecting it with \(\rho\ge1/(8DH)\) and the two linear inequalities in (2). Every retained interval, including singletons, is a closed line segment of actual normalized directions by (2). Any extra directions due to outward rounding are also certified. Lines 11–35 bound the maxima independently by concavity of \(\log|p|\). In grid units the log derivative lies between \(l/A\) and \((l+D)/A\), by integer floors of the reciprocal terms. Exact rationals resolve ambiguous bisections. The maximum is within one grid unit of the last midpoint. The tangent line and \(e^r\le1/(1-r)\) give the upper bound. Values and the exterior capacity use one common scale, rounded outwards.

Lines 56–100 check both ends of a segment under the same traversal, bisecting only when necessary. At a starting triple \(k\), let \(d=\sum B_{k_l}a_l\), \(q=\operatorname{sgn}(B_{k_r}a_r)\) for a fixed moving slot \(r\). The test requires \(qd<0\), allowing equality only at the separately realized reflected point. A traversal by \(\delta=\pm1\) has initial parameter sign \(\delta q\), hence opposite initial and terminal defects. Every stationary capacity test is a pair of homogeneous linear inequalities with fixed mover sign, as in [FINITE.md lines 63–67](../ref-odd/FINITE.md). The inequality with a nonpositive left side holds automatically. Thus the endpoints suffice even if a stationary coefficient changes sign. Independently scaling each endpoint by a positive integer preserves every test. Reflection is exact, the left exterior capacity is cut to \(D/2\), and the right one to \(D\).

The extended run covers all 121 odd degrees 9 through 249. Of 15,488 candidate windows, 10,224 were empty after intersection and 5,264 were covered by 5,291 closed segments, maximum subdivision depth 3. No sampling or floating-point decisions are involved.

### Large plane degrees

For completeness the following is the variant suggested at [REVIEW.md line 86](../ref-odd/REVIEW.md). Let \(D\ge251\), \(A=\lfloor7D/20\rfloor\), and \(\rho\ge1/(8DH)\). For \(1\le k<K\), shifting the preceding gap gives
\[
  k/(D-k)\le M_k/M_{k-1}\le(k+1)/(D-1-k).
\]
Thus these ratios are nondecreasing through \(k=K\), using \(M_K/M_{K-1}=1\). Summing the upper bounds after taking negative logs and using \(\log((1+z)/(1-z))\ge2z\) gives
\[
 \log(M_A/M)\ge2(K-1-A)^2/D>0.04D>\log(8D(1+\log D)).
\]
The last comparison holds at 251 and its margin increases. Choose \(0\le h\le K-A-1\) of parity \((-1)^h=-\operatorname{sgn} a_2\) with
\[
 M_{A+h+1}/M_A\le\rho\le M_{A+h-1}/M_A.
\]
Successive intervals share endpoints, start at or above 1 and finish at \(M/M_A\). For \(i=A,A+1\), \(j=i+h\), monotonicity of the one-step ratios yields \(M_j/M_{i-1}\le\rho\le M_{j-1}/M_i\). For \(h=0\) the upper bounds simply exceed 1. Now \(1\le s=D-i-j\le j-1\), and the third input on either traversal is at most \(\max(\rho M_i,M_j)\le M_{j-1}\), within both incident capacities. So (2) holds for each row. If \(h=0\), the signs on the two rows disagree unless \(\rho=1,a_3=0\), covered by reflection. If \(h>0\),
\[
 C_s/C_j\le C_s/C_A\le(7/13)^{D/20-3}<1/D .
\]
The last comparison holds at 251 and improves thereafter. Thus both ratios \(C_i/C_j\) lie in \(\rho(1-1/D,1+1/D)\), but their quotient is \(1+hD/((D-1-j)(i+1))\ge1+4h/D>(D+1)/(D-1)\), a contradiction.

## 3. The dominant case, common estimates

Now \(0\le\rho\le M/D\). The coordinate line \(\rho=0\) is realized by \(x_1=D\), the rest zero. Assume \(\rho>0\). We use the following upper bounds \(\mu\) for \(M/D\).
\[
 \mu_9=0.000536,\quad \mu_{11}=0.000121,\quad
 \mu_D=1/(3D C_K)\quad(D\ge13).
\]
On the middle gap \(g(z)=\log|p(K+z)|\) has \(g'(1/2)=2/D\) by telescoping and \(g''\le-8\) from the two nearest roots. Therefore \(M\le |p(K+1/2)|/(1-1/(4D^2))\). The product \(C_K|p(K+1/2)|=\tfrac12\prod_{r=1}^K(1-1/(4r^2))\) decreases, so only 9, 11, 13 need checking. [constants.py](constants.py) verifies the scalar bounds with rational arithmetic, including all base cases below. For \(D\ge13\) the ratio of successive central binomials is \(4D/(D+1)\), while \(H_{D+1}/H_{D-1}<1.1\).

Use \(X=X_0, X_k, Z,\sigma,R\) from ODD.md lines 57–61 and 83. Set
\[
 e(v)=X(v)-v,\qquad E(t)=\sum_{l>1}e(a_l t)=R(t)-\sigma t\ge0 .
\]
These formulas apply whenever the individual branches exist. For \(u\ge0\), \(y=-X(-u)\) satisfies \(u=y\prod_{r=1}^{D-1}(1+y/r)\), with \(ue^{-Hu}\le y\le u\) and \(0<y'\le1\). Thus \(e(-u)\le H u^2\) and \(e(-u)\ge H u^2e^{-2Hu}\). For positive \(v\), \(X(v)\ge v\) and \(e(v)\ge H v^2\) by expanding \(\prod_{r=1}^{D-1}(1-X(v)/r)^{-1}\), whose coefficients are nonnegative. At any critical endpoint the inequalities follow by continuity.

For \(q\ge1\), on available branches,
\[
  e(qv)\ge q e(v),\qquad e(qv)\ge q^2 e^{-2H(q-1)|v|}e(v).           \tag{3}
\]
For \(v\ge0\) even \(q^2\) is valid. In fact \(X(qv)\ge qX(v)\) since \(X(v)/v\) increases, then use the same reciprocal product for \(e(v)/v\). For \(v=-u<0\), \(y(qu)\le qy(u)\) and \(y(qu)/y(u)\ge q\exp(-H(q-1)u)\) by taking logs of the product and using \(y'\le1\). Now \(e(-u)\) is a polynomial in \(y\) with nonnegative coefficients starting in degree 2. This proves both inequalities. For \(D=9,11\) and \(|v|\le D\mu\) we also have \(e(v)\le1.05Hv^2\), since the positive branch satisfies \(X(v)\le1.02v\) by evaluating \(p(1.02v)\ge1.02v(1-1.02Hv)\).

The initial derivative argument of ODD.md lines 69–81 applies with these bounds. For clarity, the path to \(-0.9D\) gives \(\sigma>-5/4\) since \(-1+9D/8>D\). For the two tests with first root 0 and the other roots \((D-1,1)\) or \((D-2,2)\) take \(\xi=1/(2H), v_*=p(\xi)\). At any of the four nonzero roots,
\[
 p(k+z)=B_k^{-1}z\prod_{r\ne k}(1+z/(k-r)).
\]
For \(|v|\le\mu\), \(|z|\le2C_k |v|\le D^2\mu<1/20\), the product is at least \(1-2H|z|>3/4\) and its logarithmic derivative times \(|z|\) is at most \(2H|z|/(1-|z|)<1\). Here \(2HD^2\mu<1/4\). Thus \(|X_k(v)-k|\le2C_k|v|\). The endpoint defect is at least \((\sqrt e-5/4-2D^2\mu)v_*>0\). It follows that all \(1+\sigma-Da_k\) are nonnegative. If all vanish, all tail coefficients equal \(c\) with \(1+(n-D)c=0\), forcing \(n>D,c<0\) by the bound on \(\mu\). The second test gives derivative \((C_2-1)c<0\), impossible. At least one derivative is strictly positive.

Put \(c(t)=Z(t)-D\). The exterior path with all other roots at 0 has negative defect. With any strictly positive derivative slot \(k\) at root 1 the defect stays positive. Thus
\[
  R(S)<-c(S),\qquad R(T)>-c(T)-[X_1(a_kT)-X(a_kT)] .             \tag{4}
\]
Use the first inequality wherever the root-zero branches exist, the second up to the indicated root-1 capacity. All positive inputs to the stationary inverse branches below are at most \(1/(4H)\), except in §6 where \(M_0>0.12\) is checked directly. Negative inputs in actual root-zero slots stay strictly above \(-D\). In particular all paths are interior. We will often bound \(E(T)\) by using (3) on \(R(qT)-qR(T)=E(qT)-qE(T)\).

## 4. All odd degrees at least 13

Let \(U=D(D+1), T=7U/3\). Then
\[
  \mu T<0.012,\quad 6H\mu T<0.22,\quad
  \min(|p(0.7)|,|p(1.3)|)>\mu T,
  \quad c(T)<1.5,\qquad p(D+1/3)<T/12 .
\]
All hold at 13. When \(D\) increases by two, \(\mu T\) is multiplied by \((D+3)/(4D)<0.31\), whereas the two fixed-point magnitudes are multiplied by \((1-x/D)(1-x/(D+1))>0.8\). The ratio \(p(D+b)/U=\prod_{j=2}^{D+1}(1+(b-1)/j)\) increases for \(b=1.5\) and decreases for \(b=1/3\).

Choose a strictly positive derivative slot. Then \(|X_1(a_kT)-1|\le0.3\), hence \(R(T)>-2.82\). Also \(R(6T)<-1\). By (3),
\[
 (36e^{-10H\mu T}-6)E(T)\le R(6T)-6R(T)<6(2.82)-1,
 \qquad 36e^{-10H\mu T}-6>18 .
\]
It follows that \(\sigma T>-4\). At \(t=p(D+1/3)\), \(R(t)\ge\sigma t>-1/3\), contrary to (4).

## 5. Two boundary tests for 9 and 11

For these two degrees put \(U=D(D+1)\). One may choose **any** anchor \(k>1\) at root 1 in (4). Indeed first take a strictly positive slot at \(T=35\), \(q=4\). We have \(35\mu<\min(0.02,|p(0.7)|,|p(1.3)|)\) and \(140 H\mu<1/4\). Thus \(R(35)>-2.32\), \(R(140)<0\). The coefficient \(16e^{-6H\mu T}-4>7\) in (3) gives \(\sigma T>-4\), hence all derivatives are positive.

At \(t=p(D+0.4)\), (4) gives \(\sigma<-1/63\) for 9 and \(\sigma<-1/85\) for 11, since \(t<25.2,34\) respectively. Consequently there are at least 29 negative entries for 9 and at least 97 for 11 by \(\rho\le\mu\). This guarantees the distinct slots used below.

Start the first coordinate at zero and the remaining roots at **total \(D+1\)**. Take \(t\) down to \(-D\). The initial defect is 1, all other inputs are bounded by \(\rho D\le M\), and only the terminal first coordinate may hit \(-1\). The terminal defect cannot be strictly negative, since otherwise a zero occurred earlier. We obtain the useful bound
\[
  R(-D)\ \ge\ \sum_{l>1}[X(-Da_l)+r_l-X_{r_l}(-Da_l)].             \tag{5}
\]
This uses no witness on the boundary.

For \(D=11\) use the largest tail entry at root 5 if negative, root 6 if positive. Fill the remaining total 7 or 6 with negative slots at 1, all others zero. A negative slot at 1 contributes positively to (5). For \(k=5,6\) the largest entry moves left by \(z\), with \(|p(k-z)|\le z/C_k\) by pairing the factors in the product at the root. Since \(X(v)\ge v\) this proves
\[
                      R(-11)/11\ge209\rho.                        \tag{6}
\]

For \(D=9\) let \(u\) be the largest positive tail entry, or 0 if absent, and \(v\ge v_2\ge b>0\) the three largest absolute values of negative entries. A negative slot at 3 contributes at least \(54D|a_l|\) to (5). Indeed \(|p(3-z)|\le(z/56)\exp(0.45z-z^2)\le(z/56)e^{81/1600}< z/53\) from pairing the factors at distances 1, 2, 3 and bounding the unpaired two. A positive slot at 4 contributes at least \(69Du\) by the paired-product bound at the center. The allocations \((3,3,3,1)\) on negative slots and \((4,3,3)\) on the largest positive and first two negative slots yield
\[
  R(-9)/9\ge54(v+v_2+b),\qquad
  R(-9)/9\ge69u+54(v+v_2)\quad(u>0).                              \tag{7}
\]

### Degree 11

If all tail entries are nonpositive, take \(T=\min(7U/3,0.015/\rho)\). Then \(c(T)<1.5\), \(X_1(a_kT)\le1.3\), \(R(T)>-2.815\). Since \(R(T)\le e^{-0.015H}\sigma T\), we get \(-\sigma T<2.95\). This excludes the first value of \(T\) by \(\sigma<-1/85\). Otherwise
\[
 R(-11)/11\le(1+1.05 H D\mu)(-\sigma)<1.005(2.95)/T<209\rho,
\]
contradicting (6).

If a positive entry exists choose it at root 1. Let \(T=\min(3.8 U,0.025/\rho)\), \(S=3T\). We have \(T>200\), \(c(T)<1.7\), \(R(T)>-2.7\), \(R(S)<-1\), since \(X_1(a_kT)\le1\) and \(0.075H<1/4\). The multiplier \(9e^{-4H(0.025)}-3>3.6\) gives \(E(T)<2\), \(-\sigma T<4.7\). Again \(T=3.8U\) is impossible. By §3,
\[
 E(-D)\le 1.5(D/T)^2 E(T),\qquad
 (T/D)R(-D)<4.7+3D/T<209(0.025),
\]
contrary to (6).

## 6. Degree 9

If \(u=0\), let \(T=\min(250,0.020/b)\) and choose an anchor of magnitude at most \(b\). Then \(c(T)<1.6\), \(R(T)>-2.92\) since \(|p(1.3)|>0.020\). Outside the two largest negative slots the negative-argument estimate in §3 gives
\[
 -\sigma T < 2.92e^{0.020H}+2vT<3.09+2vT .
\]
This excludes \(T=250\) by \(\sigma<-1/63\). Otherwise
\[
 (T/D)R(-D)<1.02(3.09+2vT)<54(vT+0.040)
\]
since \(vT\ge0.020\). This contradicts (7).

Let \(u>0\) and put the slot of size \(u\) at 1. Set \(r=\max(u,b),\ T=\min(500,0.06/r)\), so \(T>111\). Positive inputs up to \(2T\) are at most \(0.12<p(0.3)\). Write \(L=X_1(uT)-X(uT)\le1\). When \(uT=0.06\), \(L\le0.61\) by \(p(0.68)<0.06\), \(p(0.07)<0.06\). Since \(p\) is increasing and convex on the right exterior, \(c\) is concave there as a function of its input, so \(2c(T)-c(2T)\) increases with \(T\). Direct evaluation gives \(c(500)<2.01,\ c(1000)>2.45\). Consequently
\[
 -R(T)<2.01+L,\qquad E(2T)-2E(T)<1.57+2L .                       \tag{8}
\]

Separate the at most two negative entries exceeding \(b\) in modulus as a set \(A\), with \(B\) all remaining tail indices. For either subset a subscript on \(E\) denotes its partial sum. Section 3 gives
\[
 E_A(T)\le2H(500\mu)^2<0.4,\qquad (T/D)E_A(-D)\le2(1.05)H(500)D\mu^2<0.008 .
\]
All terms of \(E(2T)-2E(T)\) are nonnegative. On \(B\) the multiplier in (3) is \(4e^{-2H(0.06)}-2>0.88\), so
\[
 E_B(T)<(1.57+2L)/0.88,\qquad E_B(-D)\le1.5(D/T)^2 E_B(T).
\]
In particular \(-\sigma T<3.01+0.4+3.57/0.88<500/63\), excluding the cap \(T=500\). We have
\[
 (T/D)R(-D)<2.01+L+0.408+(1+1.5D/T)(1.57+2L)/0.88.               \tag{9}
\]
If \(r=b\), the right side is below 8 while (7) gives at least \(162(0.06)>8\). If \(r=u\) and \(v>u\), use \(L\le0.61\) to get a right side below 7, whereas (7) gives at least \(123(0.06)>7\).

Finally \(r=u\) and \(x=v/u\le1\). Apply (3) to **all** entries, using the stronger factor 4 on the positive entries and \(4e^{-2H(0.06)x}\) on the negative ones. The reciprocal multiplier \(1/(4e^{-2H(0.06)x}-2)\) is convex on \([0,1]\), hence bounded above by \(0.5+0.64x\) using the endpoints. Thus \(E(T)<2.79(0.5+0.64x)\) and \(E(-D)\le1.5(D/T)^2 E(T)\). For \(T\ge200\),
\[
 (T/D) R(-D) < 2.62+(1+13.5/200)2.79(0.5+0.64x)<0.06(69+54x).
\]
For \(111<T<200\) the same comparison holds with \(2.11\) and \(111\) in place of \(2.62\) and \(200\), because \(c(200)<1.5\). Both linear comparisons need only their endpoints. This contradicts (7) and completes the proof.

## Reproduction

Run in this directory, sequentially.

```sh
nice -n 15 python3 -IBS constants.py
nice -n 15 python3 -IBS central.py 9 249
```

constants.log and extended.log record the runs. In the program, decimal constants are strings converted to exact fractions. Runtime measurements do not affect decisions. This is a mathematical argument with a computer-aided finite plane check, without formal proof-assistant verification.
