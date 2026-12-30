"""One-variable exact sign checks and numeric output of the continuation."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import runpy, os, sys
assert __debug__
L=Q(1321,1000); R=Q(34,25)
class P(tuple):
    def __new__(cls,x):
        if isinstance(x,(int,Q)):x=(x,)
        z=list(map(Q,x))
        while len(z)>1 and z[-1]==0:z.pop()
        return tuple.__new__(cls,z)
    def __add__(a,b):
        b=P(b); return P([(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))])
    __radd__=__add__
    def __neg__(a):return P([-x for x in a])
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return b+(-a)
    def __mul__(a,b):
        b=P(b); c=[Q()]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]+=x*y
        return P(c)
    __rmul__=__mul__
    def __truediv__(a,b):return a*Q(1,b)
    def __pow__(a,n):
        assert n>=0
        return P(1) if n==0 else a*(a**(n-1))
    def __call__(a,t):return sum(x*t**i for i,x in enumerate(a))
    def derivative(a):return P([i*x for i,x in enumerate(a)if i])
    def positive(a,label):
        n=len(a)-1
        # Power basis at t=L+z(R-L), then Bernstein on [0,1].
        p=[sum(a[i]*comb(i,k)*L**(i-k)*(R-L)**k for i in range(k,n+1))for k in range(n+1)]
        b=[sum(p[k]*comb(i,k)/comb(n,k)for k in range(i+1))for i in range(n+1)]
        assert all(x>0 for x in b),(label,b)
        print('PASS',label,'degree',n,'min coefficient',min(b))
L=Q(2355,232);R=Q(34425,3217)
s=P([0,1]); g=P(1); A=(191*s+2025)/404;B=s;E=2*(B-A)
assert (A-8*E)(R)==0 and (A-8*E)(L)>0
(12-3*B+2*A).positive('3d-2D < 12')
(A-Q(981,100)).positive('D > 9.81')
den=A**2
u1=(16*A-B-135)*A/6
u2=den-g*(6*A-13*E)
u3=(Q(15,2)*g+4*E/3)*A
(u2-u1).positive('u1 < u2');(u3-u2).positive('u2 < u3')
def signs(U):
    x=2*den-U
    f=(den+3*U/8-11*E*A/12)*(2*A*x-(21*g-A+E/6)*den)-Q(27,2)*x*den*g
    t=2*den*((6*A-13*E)*A*g+A*(U-den))/3
    return f,f+t
assert signs(u1)[0]==P(0)
assert signs(u2)[0]==signs(u2)[1]
signs(u2)[0].positive('F(u2)=G(u2)>0 after multiplication by (2-u2)gA^4')
signs(u3)[1].positive('G(u3)>0 after multiplication by (2-u3)gA^4')
assert A(L)==Q(9105,928) and A(R)==Q(32400,3217)
print('PASS d,D,Lp,Lq',R,A(R),2/A(R),3/(150-4*R),'epsilon',E(R)/A(R))
# Identity for arbitrary D,d after clearing denominators. Degree at most two.
for d in (1,2,3):
    D=s
    qD=(135+d-4*D)/6
    Up=2*D-qD
    epsD=2*d-2*D
    num=(D+3*Up/8-11*epsD/12)*(2*qD-21+D-epsD/6)-Q(27,2)*qD
    assert num==(404*D-191*d-2025)/4, num
print('PASS edge identity')
