"""Exact interval proof of an algebraic optimizer, using a local contraction.
All calculations are rational, including residuals and Jacobians. No search
is used except to center the box. Existence alone suffices.
"""
from pathlib import Path
import os,sys,platform,hashlib,time
from fractions import Fraction as Q
assert __debug__ and sys.flags.isolated and os.nice(0)>=15
class I:
    def __init__(self,l,h=None):
        self.l=Q(l)
        self.h=Q(l if h is None else h)
        assert self.l<=self.h
    def __add__(a,b):
        if isinstance(b,J):return NotImplemented
        b=interval(b)
        return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return I(-a.h,-a.l)
    def __sub__(a,b):return a+-b
    def __rsub__(a,b):return b+-a
    def __mul__(a,b):
        if isinstance(b,J):return NotImplemented
        b=interval(b)
        c=[x*y for x in (a.l,a.h)for y in (b.l,b.h)]
        return I(min(c),max(c))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=interval(b)
        assert b.l>0
        return a*I(1/b.h,1/b.l)
    def __rtruediv__(a,b):return interval(b)/a
    def __abs__(a):return max(abs(a.l),abs(a.h))
    def __pow__(a,k):
        assert k==2
        return a*a
    def __lt__(a,b):return a.h<interval(b).l
    def __gt__(a,b):return a.l>interval(b).h
    def __repr__(a):return '['+str(float(a.l))+','+str(float(a.h))+']'
def interval(v):return v if isinstance(v,I)else I(v)
N=13
class J:
    def __init__(self,a,b):self.a,self.b=a,b
    def __add__(a,b):
        if not isinstance(b,J):return J(a.a+b,a.b)
        return J(a.a+b.a,[x+y for x,y in zip(a.b,b.b,strict=True)])
    __radd__=__add__
    def __neg__(a):return J(-a.a,[-x for x in a.b])
    def __sub__(a,b):return a+-b
    def __rsub__(a,b):return b+-a
    def __mul__(a,b):
        if not isinstance(b,J):return J(a.a*b,[x*b for x in a.b])
        return J(a.a*b.a,[a.a*y+b.a*x for x,y in zip(a.b,b.b,strict=True)])
    __rmul__=__mul__
def eqn(p):
    B,x,y,eta,beta,e,t,u,v,a,b,z,K=p
    T=134+e
    D=120
    G=B*(1+t)
    H=a*T+b*(B-T)
    def slope(a,u):
        return (1-beta)*z*t*u+beta*a*t*u-eta*a*z*u-(1-eta)*a*z*t
    return [
        G-260-e-T*u-(D+12)*v,
        slope(a,u),slope(b,v),
        (2*(G+H)+12*K)*t-(B+24)*(eta*(t+1)*(t+1)+beta*z*t+(1-beta)*b*t),
        (1-eta)*(1+u)*(1+u)*z+(1-beta)*(a-b)*u*z-beta*(1+z)*(1+z)*u,
        (B-e)*z-e-H,
        B*t*t-B+x+y,T*u*u-T+x,(D+12)*v*v-D+y,T*a*a-x,(B-T)*b*b-y,
        (B-e)*z*z-x-y+e,(K-2)*(K-2)-8]
def basis(i):return [Q(i==j) for j in range(N)]
def jac(p):return [r.b for r in eqn([J(x,basis(i))for i,x in enumerate(p)])]
def inv(m):
    rows=[row+basis(i)for i,row in enumerate(m)]
    for i in range(N):
        k=next(j for j in range(i,N)if rows[j][i])
        rows[k],rows[i]=rows[i],rows[k]
        rows[i]=[x/rows[i][i]for x in rows[i]]
        for j in range(N):
            if j!=i:rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    assert all(row[:N]==basis(i)for i,row in enumerate(rows))
    return [row[N:]for row in rows]
def mult(A,x):return [sum(a*b for a,b in zip(row,x,strict=True))for row in A]
def root(verbose=False):
    p=list(map(Q,'258.8794638057933 67.11168287218236 62.11265959955747 0.9508702091960832 0.04969298228758175 0.00013244905626579 0.70769485418044 0.70651754455654 0.66222387270402 0.70769552721054 0.7052527373424 0.70651803736954 4.82842712474619'.split()))
    for _ in range(2):
        p=[round(x-y,40) for x,y in zip(p,mult(inv(jac(p)),eqn(p)),strict=True)]
    A=inv(jac(p))
    r=Q(1,10**28)
    W=[I(x-r,x+r) for x in p]
    L=jac(W)
    m=max(map(abs,mult(A,eqn(p))))
    c=max(sum(abs(y-Q(k==j)) for j,y in enumerate(mult(A,x))) for k,x in enumerate(zip(*L)))
    assert m<r/2 and c*N<Q(1,2)
    B,x,y,eta,beta,e,t,u,v,a,b,z,K=W
    T=134+e
    assert 0<eta<1 and 0<beta<1 and all(i>0 for i in W) and K>2
    assert a>b
    cx=(1-eta)*(2+u+1/u)+(1-beta)*(a-b)
    cy=(1-eta)*(2+v+1/v)
    assert 0<cx<cy
    val=(2*(B*(1+t)+a*T+b*(B-T))+12*K)/(B+24)
    assert Q('4.62359809935325')<val<Q('4.62359809935326')
    if verbose:
        print('radius',r,'displacement',float(m),'norm bound',float(c*N))
        print('centers in order B x y eta beta e t ux uy vx vy z K')
        for q in p:print(q)
        print('cx cy value',cx,cy,val)
    return W,val
if __name__=='__main__':
    print(platform.platform(),sys.version,os.nice(0),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    root(True)
    print('PASS CPU seconds',time.process_time())
