"""Exact Cartesian quartic certificate. No symbolic packages."""
if not __debug__: raise SystemExit('enable assertions')
from fractions import Fraction as Q
from itertools import product
from math import prod
a0=Q(1,2)
epsilon=Q(1,4096)
r=Q(1,8)
s=2
def f(a,t):
    return t*(t-a)*(t-1)*(t-s)
def q(a,x,y):
    return (a-1)*((x-a)*(x-1)+(y-a)*(y-1))+a*(x-1)*(y-1)
def H(a,x,y):
    return (x-s)*(y-s)*q(a,x,y)+f(a,x)+f(a,y)
def H0(x,y):
    return (x*x+x*y+y*y)-Q(5,2)*(x**3+y**3)+Q(1,4)*(x*y*y+x*x*y)+(x**4+y**4)-Q(1,2)*(x**3*y+x*y**3)+Q(1,2)*x*x*y*y
def Hdiff(a,x,y):
    return ((x-2)*(y-2)*(x*x+y*y+x*y-(a+Q(3,2))*(x+y)+2*a)-x*(x-1)*(x-2)-y*(y-1)*(y-2))
def rank(A):
    A=[list(map(Q,R)) for R in A]
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None: continue
        A[i],A[k]=A[k],A[i]
        for i in range(k+1,len(A)):
            c=A[i][j]/A[k][j]
            A[i]=[x-c*y for x,y in zip(A[i],A[k])]
        k+=1
    return k
if __name__=="__main__":
    for a,x,y in product(range(5),repeat=3):
        assert H(a0,x,y)==H0(x,y)
        assert H(a,x,y)==H0(x,y)+(a-a0)*Hdiff(a,x,y)
    print("Both polynomial identities hold on 5^3 nodes, individual degrees <=4.")
    a=a0-epsilon
    roots=(Q(0),a,Q(1),Q(2))
    G=list(product(roots,repeat=2))
    X=[(x,y) for x,y in G if not H(a,x,y)]
    T=[(x,y) for x,y in G if H(a,x,y)]
    print("a =",a, "vertices =",len(G), "zeros =",len(X))
    assert set(T)=={(0,0),(a,a),(0,1),(1,0)}
    for x,y in T:
        print("  omitted",x,y,"H =",H(a,x,y))
    assert H(a,0,0)<0
    for j in range(4,8):
        A=[[x**i*y**k for i in range(j+1) for k in range(j+1-i)] for x,y in X]
        rk=rank(A)
        assert rk==len(X)==12
        W=[[f(a,x)*x**i*y**k for i in range(j-3) for k in range(j-3-i)]+[f(a,y)*x**i*y**k for i in range(j-3) for k in range(j-3-i)]+[H(a,x,y)*x**i*y**k for i in range(j-3) for k in range(j-3-i)] for x,y in product(range(j+1),repeat=2)]
        rkW=rank(W)
        assert rkW==(j+1)*(j+2)//2-12
        print("  degree",j,"rank evaluation",rk,"rank product",rkW)
    derivative=4*r**3+7*r-2*a
    rem=(s+r)**2*(3*r*r+4*r+1)+2*r*(1+r)*(s+r)
    margin=(Q(1,2)-Q(11,4)*r)*r*r
    print("derivative upper",derivative,"< 0")
    print("difference coefficient upper",rem,"< 8")
    print("boundary baseline",margin,"margin",margin-epsilon*rem,"> 1/2048")
    assert derivative<0 and rem<8 and margin-epsilon*rem>Q(1,2048)
