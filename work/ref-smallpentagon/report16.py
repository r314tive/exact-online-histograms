s=open('RESULT17.md').read().replace('common denominator 17','common denominator 16').replace('le 17','le 16').replace('(2,2,3,2,8)','(2,2,3,2,7)').replace('(8,3,2,3,1)','(7,3,2,3,1)').replace('divided by 17','divided by 16').replace('verify17.py','verify16.py').replace('verify17a.log','verify16a.log').replace('171418,129021,166251,134070,399240','180607,139792,174547,145631,359423').replace('-d=-0.105','-d=-0.15').replace(r"\min T>d\sum T",r"\min T>d(\sum T-\min T)").replace("five corrections","five corrected forms").replace("Otherwise along the concatenated","Along the concatenated").replace("0.51","0.44")
s=s.replace(r"with parameter-dependent scalar \(\tau>0\). At every fixed point the residuals",r"with a continuous scalar \(\tau\). At every fixed point \(\tau>0\) and the residuals")
s=s.replace("Outputs are in that box. Thus inputs at a fixed point are unchanged by clipping.","Clip outputs back to the same box. Inputs at a fixed point are unchanged by clipping. The bounds below show that the equations used at fixed points are exact.")
s=s.split('1. For the outgoing half')[0]+r'''1. For the outgoing half of edge 0 take \(\tau=\tau_0\), \(0\le t\le1\), with \(x,w,z\in[-d,d]\), \(-d\le y\le1\). Before clipping, the outputs are
\[
 y'=t+(1-t)D_2/d,\quad
 x'=d+t(D_2-d)/\max(y,0.001),\quad w'=D_3,\quad z'=D_1.
\]
At fixed points \(y>0.001\), and the unclipped equations imply \(xy=D_2\). Only residual 4 can survive since \(h_0+xD_3/\epsilon=\tau a_0\).
2. For the incoming half of edge 4, use \(\tau=\tau_4\), prescribe \(x\) decreasing from 1 to \(d\), and take \(y,w,z\in[-d,d]\). Output
\[
 y'=D_2/x,\quad w'=D_0/x,\quad z'=D_1 .
\]
Only residual 3 can survive. Rotate this rule one position to finish edge 0.
3. At \(t=1\) first raise the lower clipping limit of \(y\) to 1, which preserves the fixed point equations since \(y'=1\). At this midpoint \(X_0=X_1=1\) the two rules agree for a given \(\tau\). Interpolate linearly between their choices of \(\tau\). At a fixed point, multiplying each choice's difference from \(\tau\) by its positive denominator gives the same residual 0, using \(x=D_2,w=D_3\). Because \(\tau\) is intermediate that residual must be zero. Only residual 4 can survive.
4. To pass an intervening vertex where edges 4 and 0 are both available, keep \(x=d\) in the incoming rule and interpolate \(\tau\) from \(\tau_4\) to \(\tau_0\). Residuals 3 and 4 equal
\[
 \frac{a_0-da_3}{d}(\tau-\tau_0),\qquad
 (a_4-ya_1)(\tau_4-\tau),
\]
respectively. They have the same weak sign. At \(\tau_0\), \(D_0/d=D_3\) identically, so we have the outgoing rule with \(t=0\), \(x=d\), upper limit \(y\le d\). To match the outgoing box continuously first raise that upper limit to 1, then lower the lower clipping limit of \(x\) from \(d\) to \(-d\). At every fixed point here \(x'=d\).

The routine `path` verifies the following assertions by outward interval arithmetic with the variables \(a_i\) ranging independently over their entire allowed intervals. For the incoming, vertex and midpoint maps the unclipped free outputs lie strictly inside the box at all fixed points, and \(\tau>0\). To check this it starts with the whole box and four times intersects the possible \(w,z\) with their clipped images, retaining every possible fixed point. At the midpoint it suffices to check both choices of \(\tau\) before averaging. For the outgoing map the same check gives exact \(w,z\), \(D_2<d\), and
\[
 y\le0.001\implies D_2/d>0.001,\qquad
 y>0.001\implies \tau>0,\quad D_2>-dy .
\]
The first case is impossible at a fixed point. The output \(y'\) cannot be clipped at such a point in the second case either. In the transitional boxes where \(t=0,x=d\) and the upper clipping limit lies in \([d,1]\), the checker also verifies \(D_2/d<y\) whenever \(y\ge d\). Thus \(y=t+(1-t)D_2/d\), which implies \(D_2/y\le d\). The raw output \(x'=D_2/y\) is therefore in \((-d,d]\) and is unchanged.

### Propagating the sign

Take the maximal connected chain of available edges containing the maximal edge. At the outgoing start of the maximal edge relabel \(j=0\). Every fixed point has \(x=d\), \(y>0\), \(R=G_0/G_4>0\). Negative residual 4 would require
\[
 a_4>y a_1+(a_0-da_3)/R\ge-y+(1-d)/R>0.937.
\]
If negative is a common sign then edge 4 is also available. At its outgoing start the analogous bound is
\(a_3>y+(0.937-d)/R>1.10\), using the new endpoint's \(y,R\), contradicting normalization. Therefore every available edge in this chain admits a positive fixed point at its incoming end. Relabeling that end as vertex 0, we obtain from positive residual 3
\[
 a_0>d a_3+R(a_4-ya_1),\qquad w>D_3.
\]
For clarity undo the local rotation and let \(a_0=1\) globally. Given lower and upper bounds \(L,U\) on \(a\), use
\[
 L_{i+1}\leftarrow\max\left(L_{i+1},\min_{(y,R)}
   [d L_{i-1}+R(L_i-y U_{i+2})]\right)
\]
for each successive available edge. The minimum uses interval lower bounds over the endpoint chart. The routine `endpoints` narrows the fixed-point box five times by its defining equations, using \(w>D_3\) on incoming ends. It partitions the remaining \(y\)-interval into 256 parts and discards a part only if it is disjoint from the enclosure of its own fixed-point output. All remaining parts give \(y,R>0\).

Suppose \(a_3\le0.44\). Splitting \([-1,1]\) for \(a_4\) into four equal intervals gives forward bounds at least \(0.5380,0.5229,0.4527\) for \(a_1,a_2,a_3\), a contradiction. Thus \(a_3>0.44\). Five passes through edges 0 to 3 now give bounds \(0.7461,0.6343,0.5065,0.3872\). Each step uses an available edge, starting at index zero.

### All coordinates positive

Put \(p_i=1/(a_{i-1}a_i)\), \(b_i=F_i(p)=a_i/\prod a_k\). On \(0\le X_i\le\sqrt2\,p_i\) write \(r_i=1-\epsilon h_i(X)/b_i\). To obtain \(1-u_i\le r_i\le1+v_i\) bound each monomial \(X_kX_l/b_i\) by
\[
  2p_kp_l/b_i = 2\frac{\prod a_j}{a_i a_{k-1}a_k a_{l-1}a_l},
\]
cancel factors, and use the exact lower bounds above for each remaining denominator and 1 for each numerator. Sum positive and negative coefficient contributions separately. The routine `positive` checks \(u_i<1\) and
\[
 \frac{\prod_{j\ne i-1,i}(1+v_j)}{(1-u_{i-1})(1-u_i)}<1.905<2 .
\]
Thus the positive map
\[
 X_i'=p_i\frac{\sqrt{\prod r_k}}{r_{i-1}r_i}
\]
takes this box into itself. At a Brouwer fixed point \(f(X)=b\), a contradiction. This proves coverage of every real projective direction in the interior of the simplex. By the direction criterion of Section 2, four real quadrics cannot suffice.

## Verification

Run `nice -n 15 python3 -IBS verify16.py` from this directory. The run used native Darwin 25.6.0 arm64, Python 3.14.4, one process, standard library only. Integer arithmetic and rational elimination establish the certificate. Floating point is only for log formatting. No literature search, publication or external systems were used. Earlier variants with simpler bounds are available for [Q = 17](RESULT17.md) and [Q = 18](RESULT18.md).
'''
open('RESULT.md','w').write(s)
