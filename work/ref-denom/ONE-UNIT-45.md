# Extensions of the one-unit estimate to D=4 and D=5

These use the cyclic exchanges in CYCLIC.md with no change. They give \(Q=n+D+2\) for \(D=4,n\ge4\), and \(D=5,n\ge3\). Use the same symmetric auxiliary path as in ONE-UNIT-6.md, starting at \(\alpha_i\), and write \(S=D+\delta\). For all passive coordinates y (those starting at 0) write \(Y=\sum y\) and \(p(y)=g(y)/g'(0)\). As there, a subscript \(+,-\) means evaluation at opposite times \(t_0,-t_0\).

## Quintics

The moving coordinate \(x_j\) starts at 2, the preceding \(x_i\) at 3. Stop when \(\delta=1\) for the first time in absolute parameter. Without a hit the original joined path stays in \(S<7\) as in ONE-UNIT-6.md. Let \(u=x_i-3,v=x_j-2\). The moving maximum \(B\) is below \(3/2\). Indeed \(g(2+w)=w(w^2-1)(w^2-4)\) and the critical point has \(w^2=(15-\sqrt{145})/10\), with \(0.54<w<0.55\). Consequently
\[
 |y|<3/40,\qquad -1/2<u<2/9,\qquad |v|<11/20,\qquad v_-=-v_+ .
\]
For y and the upper bound on u test the polynomial at \(3/40\) and \(3+2/9\), where its modulus exceeds \(3/2\). The lower bound on u and both bounds on v follow from the common critical point and reflection about 2. The shifts \(u_+,u_-\) have opposite weak signs, so \(Y_++Y_-\le5/2\). On the passive interval \(y-p(y)\ge(19/10)y^2\) by expanding the four factors. Thus
\[
 \sum (y_+^2+y_-^2)\le25/19,\qquad \delta_-\ge-3/2 .
\]
The two binomial terms sum to at least \(1-1/20\). For \(\delta\in[-1,0]\) use \(|\delta|(1+\delta)\le1/4\) in the product formula.

For \(P_l=\binom{x_l}3\binom{x_{l+1}}2\), the two main terms \(P_i\) sum to at most
\[
 \frac32\binom{2+11/20}2+\binom{2-11/20}2 .
\]
Indeed at most one first factor exceeds 1 and both are below \(3/2\), and the corresponding upper bound increases with \(|v|\). The passive bounds are \(|\binom y3|\le3|y|/8\), \(|\binom y2|\le43|y|/80\). For \(P_{i-1}\) use \(\binom{3+2/9}2<18/5\). For \(P_j\) use \(|\binom{x_j}3|\le 2/5\), bounding the factors on \([29/20,51/20]\). Thus the sum of absolute values over both times is at most
\[
 \frac32\binom{2+11/20}2+\binom{2-11/20}2
 +2\frac38\frac3{40}\frac{18}5
 +2\frac25\frac{43}{80}\frac3{40}
 +\frac38\frac{43}{80}\frac{25}{19}<\frac{19}5 .
\]
After division by 4 this is strictly less than the preceding lower bound \(19/20\). Hence \(h(t_0)+h(-t_0)>0\), finishing the argument.

## Quartics

Now \(\alpha_i=(2,1,1)\) on the three consecutive active coordinates \(i,j=i+1,l=i+2\). The pivot j moves on \([1,2]\), which has maximum \(9/16\). Write \(w=w(|t|)\in[0,1/2]\) for the displacement from 1 into this gap at height \(|ta_j|\). Thus
\[
 w(1-w^2)(2-w)=|ta_j|.
\]
All three active displacements from their initial roots have absolute value at most w, by reflection and comparison with the outer gaps. Each displacement has opposite weak signs at opposite times. The two moving branches in the primary motion differ by \(1-2w\). Every passive coordinate satisfies
\[
 |y|<1/8,\qquad |y|\le w/2 .
\]
For the first test \(g(1/8)\) in modulus. For the second note
\[
 |g(w/2)|=w(2-w)(2-w/2)(3-w/2)/4\ge w(1-w^2)(2-w),
\]
and the negative side gives a larger modulus.

Stop now at the first hit of \(\delta=1+w\) in absolute parameter. Without a hit the joined path has \(S<4+1+w+(1-2w)\le6\). At a hit
\[
 Y_++Y_-\le 2+5w,\qquad \delta_-\ge -1-4w\ge-3.
\]
Also \(y-p(y)=y^2(11/6-y+y^2/6)\ge5y^2/3\), giving \(\sum(y_+^2+y_-^2)\le27/10\). The two binomial terms add to at least
\[
 \binom{4+w}4-1/16 .
\]
Indeed \(\binom{3+\delta}4\ge-1/16\) on \([-3,0]\) by reflection about \(\delta=-3/2\) and \(|\delta|(1+\delta)\le1/4\) for \(-1\le\delta\le0\).

Write \(P_s=\binom{x_s}2x_{s+1}x_{s+2}\). The two terms \(P_i\) add to at most \(1+(1+w)^3(1+w/2)\). Each of the three factors exceeds its starting value at at most one of the two times. Bounding the products by putting all increases on the same side proves the estimate. The remaining terms together cost at most \(7w/2\) in absolute value. Here are details accounting for wraparound.

* \(|\binom y2|\le9|y|/16\), and \(|\binom{x_j}2|,|\binom{x_l}2|\le3w/4\).
* \(P_{i-1}\) costs at most \(2(9/16)(w/2)(5/2)(3/2)=135w/64\).
* \(P_j\) costs at most \(2(3w/4)(3/2)(1/8)=9w/32\).
* When \(n=4\), only \(P_l\) remains, costing at most \(2(3w/4)(1/8)(5/2)=15w/32\).
* When \(n\ge5\), \(P_l\) costs at most \(2(3w/4)(1/8)^2=3w/128\), and \(P_{i-2}\) at most \(2(9/16)(w/2)(1/8)(5/2)=45w/256\). The wholly passive terms cost at most \((9/16)(w/2)(27/10)=243w/320\) by the square-sum bound.

Finally, three times the lower bound for the binomial sum, less these error bounds, is at least
\[
 \frac{13}{16}-\frac34 w-\frac18 w^2-\frac54 w^3-\frac38 w^4>0
\]
for \(0\le w\le1/2\). Again \(h(t_0)+h(-t_0)>0\). Since the starting value on the auxiliary path was negative, one of the two signs gives the required nonzero parameter, within the chart.
