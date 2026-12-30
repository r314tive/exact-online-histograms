"""Exact tests by polynomial interpolation, using a local index zero."""
if not __debug__: raise SystemExit('enable assertions')
from itertools import product
from fractions import Fraction as Q
assert __debug__
def H(x):
    return [Q(12*u*u+34*u*v+24*v*v-120*y*y-31*z*u+62*v*w,24)
            for i in range(5) for u,v,w,y,z in [x[i:]+x[:i]]]
def F(x):
    return [x[j-1]*x[(j+2)%5] for j in range(5)]
def G(s,t):
    return (t+Q(2,3)*s)*(t+Q(3,4)*s)
for s,t in product(range(4),repeat=2):
    h=H([s,t,0,0,0])
    assert h[0]==G(s,t) and h[2]==-5*s*s and h[3]==-5*t*t
    assert s*h[4]-t*h[1]==(2*s-t*Q(1,2))*G(s,t)
    for a0,a1,a4 in [(1,0,0),(0,1,0),(0,0,1)]:
        c=t*a1-s*a4
        assert a0*(s*h[4]-t*h[1])+c*h[0]==G(s,t)*(s*(2*a0-a4)+t*(a1-Q(1,2)*a0))
print('H and sign numerator on arbitrary edges by degrees <=3 in s,t and linearity in a OK')
for r in (Q(-2,3),Q(-3,4)):
    p=[1,r,0,0,0]
    h=H(p)
    u=[0,0,5*r*r,-h[1],5/r]
    assert all(f+g==t for f,g,t in zip(F([x+y for x,y in zip(p,u)]),h,F(u)))
    assert ([36*v for v in u]==[0,0,80,-39,-270] if r==Q(-2,3) else [48*v for v in u]==[0,0,135,-60,-320])
print('All first variations vanish, displacements agree with the integer rows OK')
for s,t,u,v,w,e in product(range(3),repeat=6):
    assert F([s,t,e*w,e*v,e*u])==[e*e*w*u,e*s*v,e*t*u,e*s*w,e*t*v]
    assert F([1,t,e*w,e*v,s])==[e*s*w,e*v,s*t,e*w,e*t*v]
print('Off-edge and vertex components by degrees <=2 OK')
for a0,a1,a4,s,t,l,m in product(range(3),repeat=7):
    for q0,q1,q4 in [(1,0,0),(0,1,0),(0,0,1)]:
        c=t*a1-s*a4
        L=s*m*a0+l*c
        T=s*m*q0+l*(t*q1-s*q4)
        S=a0*(s*q4-t*q1)+c*q0
        assert a0*T+l*S==q0*L
        assert s*(q4*L-a4*T-m*S)+t*(a1*T-q1*L)==0
print('The two reduced edge equations by degrees <=2 and linearity in q OK')
