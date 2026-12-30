# Dimension three, cubics, exact optimum Q=8

ONE-UNIT-3.md gives \(Q_{\min}(3,3)\le8\). The following argument excludes \(Q=7\), hence gives equality. It provides one odd-degree counterexample to universal attainment of the counting endpoint.

At \(Q=7\) write \(\sum_{i=1}^4 x_i=3,\ x_i\ge-1\). As in LOWER-EVEN.md the kernel is the cardinal basis of the four omitted integral nonnegative candidates. Any mixed omitted candidate must meet the set of retained pure vertices, and every pair of retained pure vertices needs a mixed omitted function supported on that pair. The arguments there for \(r=1,2\) are independent of parity and work since \((3-1)(3-1)=4\).

For \(r=3\) the mixed functions are the three pair functions. Direct the pair \(i\to j\) if its function is \(x_i(x_i-1)x_j/2\). If two edges have the same source, a direction requiring one of these two functions zero but the other two nonzero is impossible. Otherwise the orientation is cyclic. Label it \(1\to2\to3\to1\), and ask for the first edge function and the remaining pure function to vanish, the other two edge functions to be nonzero and their ratio (second over third) to exceed 2. Necessarily \(x_1=1,\ x_4\in\{0,1,2\}\) and \(x_2+x_3=k\in\{0,1,2\}\). With \(z=x_2\), the ratio is \(z(z-1)/(k-1-z)\). For \(k=2,1\) it simplifies to \(-z,1-z\), respectively. Both are at most 2. For \(k=0\) it is \(z(1-z)/(1+z)\) with \(-1<z\le1\), again at most 2.

Suppose finally that \(r=0\), and multiply the four kernel components by 6 so they are \(g(u)=u(u-1)(u-2)\) in the individual coordinates. We claim the direction
\[
                        (1,\epsilon,\epsilon,-1+\epsilon)
\]
is missed for every sufficiently small \(\epsilon>0\). If not, let \(\epsilon\downarrow0\) along a sequence with \(x+y+z+w=3\) and
\[
        g(x)=t,\quad g(y)=g(z)=\epsilon t,\quad
        g(w)=-(1-\epsilon)t,\qquad t\ne0 .
\]
By compactness all coordinates and t may be assumed convergent. The limits of y,z are roots \(c,d\in\{0,1,2\}\). Let \(R_j(v)\) be the local inverse of g at root j. Its first derivatives at zero are \((1/2,-1,1/2)\), and its second derivatives \((3/4,0,-3/4)\). In particular \(y=R_c(\epsilon t),z=R_d(\epsilon t)\) eventually.

If \(c+d=1\) then \(x+w-2=\epsilon t/2+O(\epsilon^2 t^2)\). The identity
\[
 \epsilon t=g(x)+g(w)=(x+w-2)
   \big[(x-1)^2-(x-1)(w-1)+(w-1)^2-1\big]
\]
forces the bracket to tend to 2. Since \(x+w\to2\), the limits are 0 and 2 in some order, and \(t\to0\). Let \(a\in\{0,2\}\) be the limit of x. By reflection \(w=2-R_a((1-\epsilon)t)\), whence
\[
 \frac{x+w-2}{\epsilon t}
 =\frac12+R_a''(0)(1-\epsilon/2)t+O(t^2).
\]
The remainder is uniform by integrating \(R_a'\) over the interval between \((1-\epsilon)t\) and t. The earlier formula gives \(1/2+O(\epsilon |t|)\), impossible because \(R_a''(0)\ne0\).

If \(c+d\ne1\), write \(k=3-c-d\in\{-1,0,1,3\}\). The same bracket must tend to zero. With \(A=x-1,B=w-1\) at the limit this gives \(A^2-AB+B^2=1,\ A+B=k-2\). For \(k=-1\) it is impossible, for \(k=0\) one has \(A=B=-1\), and for \(k=1,3\) one has \(AB=0\). Thus the limits of x,w are roots \(a,b\), and again \(t\to0\). Expand the sum constraint to first order in t, divide by t and pass to the limit. It requires \(R_a'(0)=R_b'(0)\). As \(a+b\ne2\) and \(a+b\le3\), only \(a=b=0,\ \{c,d\}=\{1,2\}\) remain. Then the first-order coefficient vanishes identically in \(\epsilon\), while the second-order coefficient tends to \(3/4\). Division by \(t^2\) gives the final contradiction.

The statement is an existence proof of a missed direction, without a numerical threshold on \(\epsilon\).
