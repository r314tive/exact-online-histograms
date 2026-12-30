# Dimension three, quartics, Q=9

For the one exception of the quartic row of CYCLIC.md, keep the same coordinate polynomials on \(\{0,1,2,3\}^3\). Use
\[
 h=6\binom{x+y+z-1}4-3y\binom z3-3z\binom y3
                       -xy\binom z2-xz\binom y2 .
\]
From the ordinary grid nodes of totals 1 through 4 delete, in order,
\[
 (0,1,3),\ (0,3,1),\ (1,1,2),\ (1,2,1)
\]
and add
\[
 (0,2,3),\ (0,3,2),\ (1,1,3),\ (1,3,1).
\]
The four displayed binomial products in h, without coefficients, are cardinal at the deleted nodes in that order. Their evaluation at the inserted nodes is lower triangular with diagonal \(2,2,3,3\). Thus the \(31\) evaluations are independent. Substitution over the 64 grid nodes gives no extra zero, and the coordinate polynomials ensure the kernel and simplicity assertions.

Move each coordinate through \([1,2]\). For x and y start from \((1,1,2)\), and for z from \((1,2,1)\). The h values at the left endpoints are −1, and those at the right endpoints \(4,2,2\) respectively. The middle gap has smallest capacity. For either fixed root 1 or 2 the chosen inverse branch moves by at most \(1/2\), by reflection, comparison of the adjacent gaps and the critical point at \(3/2\). Thus the total stays below 6, since the moving coordinate is strictly below 2 in the open gap and at the right endpoint the total is 5. The usual inverse-branch proof works in the chart \(q_i=(x_i+1)/9\), with the vertical direction at the origin. No additional perturbation statement is needed.
