"""Exact sufficient endpoint inequalities used in the companion manuscript. No LP.
All K-dependent checks have been scaled so that replacing 1/K by 10^-4
can only make them harder. This verifies constants, not the proof's logic.
"""
from fractions import Fraction as Q
from math import factorial

u = Q(1, 10**4)
tau = Q(108, 100)
one = Q(1)
checks = 0


def verify(name, assertion):
    global checks
    assert assertion, name
    checks += 1
    print(f"PASS {name}")


def taylor(x, degree):
    return sum(x**j / factorial(j) for j in range(degree + 1))


verify('log(27/4)<1.91', taylor(Q(191, 100), 8) > Q(27, 4))
verify('product tail ratios', Q(5, 2)*(tau+u) < Q(271, 100) < taylor(one, 6))
verify('tail after Stirling bound', 1/(u**16 * 100**20 * factorial(20)) >= 100)
verify('full-history mass', 1+9*tau < 11 and 11*u < Q(1, 2))
verify('full-history schedule', 18*u < 1/(1+tau))
verify('independent fictitious supply', 20*(1+tau)<42 and 42*tau*u < Q(1, 2))
verify('reserved fractions', 432*u**3<1 and 20+432*u<21)
verify('small rank odds bound', 2/(1-2*u) <= Q(201, 100))
verify('nonzero rank odds bound', 8/(1-u-8*u**2) <= 9)
verify('large j exception', (Q(1, 2)-u)*(1-u)/2>=Q(1, 5) and 20*u<1)
verify('small j independent coupling', Q(2, 3) > Q(201, 400)+21*u)
verify('large j independent coupling', 1/(1+tau) > (Q(10, 4)+21)*u)
verify('Markov lower schedule', 1/(1+tau)-18*u >= Q(1, 4))
verify('Markov full atom', tau/(1-u)<Q(11, 10) and 3/(one-Q(1, 10))<4)
verify('Markov marginal monotone', 1-u >= (one+tau)/4)
verify('Markov marginal lower', (one-u)/(one+tau)>Q(1, 3))
verify('Markov reverse margin', 12*(1+tau)*(tau+2*u)<30 and 48*(1+2*u)<50)
verify('Markov nonempty odds bound', 2/(1-u-2*u**2)<=3)
verify('Markov j=2 deletion', 6*(1+4*u)<7 and Q(1, 50)-216*u*u > 7*u)
verify('Markov j>=3 deletion', Q(1, 30)-216*u>78*u)
verify('Markov j=1 supply', Q(2, 11)+216*u*u*(1+u)<Q(1, 4))
verify('Markov j=1 conditional gap', Q(3, 4)-u*(1+u)>Q(1, 2))
verify('Markov exchange capacity', 3*u<Q(1, 6))
print(f"{checks} exact constant checks passed for K>=10^4")
