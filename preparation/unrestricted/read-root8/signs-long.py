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
s=P([0,1]); g=214*s-86*s**2; A=330*s**2+Q(213,2)*s+540; B=426*s+645*s**2-432; E=2*(B-A)
assert E==9*(70*s**2+71*s-216)
g.positive('g'); A.positive('D numerator'); B.positive('d numerator')
for n,label in ((A,'D'),(B,'d')):(n.derivative()*g-n*g.derivative()).positive(label+' increases')
(7*A-100*E).positive('epsilon < 7/100')
(A-Q(947,100)*g).positive('D > 9.47')
(Q(254,25)*g-B).positive('d < 10.16')
assert (172*A-106*B-135*g)*(5*B+4*A-18*g)==1944*g*(B+Q(15,2)*g)
den=A**2
u1=(2*A-B-Q(15,2)*g)*A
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
assert s*(B+Q(15,2)*g)-24*g == s*(4095*s-5568)
print('PASS right obstruction and comparison up to',R,B(R)/g(R),A(R)/g(R))
R=Q(1856,1365)
rad=runpy.run_path(str(Path(__file__).resolve().parents[1]/'read-wide8'/'quadratic.py'))
s0=rad['Q'](-71,1)/140
assert L<s0<R and E(s0)==0 and A(s0)/g(s0)==B(s0)/g(s0)==rad['H']
assert R==Q(1856,1365) and B(R)/g(R)==Q(2355,232) and A(R)/g(R)==Q(9105,928)
print('PASS h and right endpoint')
def opt(d):
    # Approximation for the report. Solve the increasing branch.
    a,b=9.,float(d)
    for _ in range(60):
        D=(a+b)/2
        if (172*D-106*d-135)*(5*d+4*D-18)<1944*(d+7.5):a=D
        else:b=D
    return b,2/b,2/b-2/d
for d in (9.5,9.6,9.75,10,2355/232):
    print('d/D/Lp/gap',d,*opt(d))
