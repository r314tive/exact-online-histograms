"""Exact endpoint arithmetic for the extension. Analytical steps are in the supplement."""
from fractions import Fraction as Q
import os,platform,sys
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
e=Q(5,8); lo=Q(10); hi=Q(192,11)
assert hi==12/(1-e/2)
assert (Q(51,5)-4)*(12-Q(3,5))<72
assert 24/lo+2+Q(3,5)==5 and 24/Q(51,5)+2+e<5
assert 2+e<Q(17,6)
assert 1+2*e==Q(9,4)
assert 1+2*e-Q(7,4)==Q(1,2)
assert (9-(2+2*e))/3>Q(7,4)
assert 1+Q(7,4)<3
assert Q(5,2)*(1+2*e)<8 and 18-4*(1+2*e)>7
assert 4*e<3
print('PASS centre, confinement, volume, separation at 7/4')
sigma=(12-lo*(1-e/2))/(1-e/2)
assert 1+sigma/2<Q(19,4)
assert 1-e/2-e/(1+e)>Q(3,10)
assert 1-e>Q(3,10)
def sig2(w):
    return (9+e+Q(15,2)-Q(15,2)*max(0,w))/(Q(13,10)-w)
assert max(sig2(0),sig2(Q(3,4)))<21
assert 1+12*Q(21,2)/(12+2+21)<Q(19,4)
assert Q(19,4)*e<3
print('PASS amplification at most 19/4, total loss <3, sigma1<=',sigma, 'sigma2 upper candidate',sig2(Q(3,4)))
theta=Q(1,5)
# b >= p2 and theta*p2 >= 6-e. The expression below is decreasing
# in theta, and concave separately in tau and D for theta<=1/5.
def gap(D,tau,theta):
    den=2-tau/2-(e-theta+Q(15,2)/D)/(1+tau)
    return (6-e)*den-theta*((1+e/2)*D+Q(15,2))
for D in (lo,hi):
    for tau in (Q(0),e):
        g=gap(D,tau,theta)
        print('gap',D,tau,g)
        assert g>0 and gap(D,tau,0)>g
assert e*(1+Q(12,2))<6
assert ((2-Q(3,5)/2+theta)*lo-16)*theta==Q(3,5)
assert ((2-e/2+theta)*Q(51,5)-16)*theta>e
assert 2+5*e/3<4
print('PASS Y usage and positivity of coefficient of v')
for excess in [Q(1,2),e]:
    D=4+72/(12-excess)
    d=D*(1+excess/2)
    assert 7*D*D-(d+64)*D+4*d==0
    assert 2/D==(2+excess)/d
    print('crossing at e,D,d',excess,D,d)
assert d==Q(705,52)
print('PASS crossings')
