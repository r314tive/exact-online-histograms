"""Quartic positive Bernstein certificate plus the quintic weight check."""
from fractions import Fraction as F
from math import comb,factorial
from itertools import permutations

def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def forms(x,y):
    l=x-2,y-1,x+y-4
    q=lambda a,b,c:a*x*(x-1)+b*x*y+c*((y-2)*(y-5)-10*x)
    return (l[1]*l[2]*q(5,2,1),l[0]*l[2]*q(1,6,1),l[0]*l[1]*q(5,8,2))

def radial(u,v):
    # F at center + r*(u,v), power coefficients in r
    rows=[forms(F(19,8)+i*u,F(11,8)+i*v) for i in range(5)]
    return list(zip(*(power(c) for c in zip(*rows))))

def power(samples):
    y=list(samples)
    p=[1]
    result=[F(0)]*len(y)
    for i in range(len(y)):
        for j,t in enumerate(p):result[j]+=F(t*y[0],factorial(i))
        p=[a-i*b for a,b in zip([0]+p,p+[0])]
        y=[b-a for a,b in zip(y,y[1:])]
    return result

O,X,Y=radial(0,0)[0],radial(1,0)[1],radial(0,1)[1]
U,V,W=cross(Y,O),cross(O,X),cross(X,Y)
det=dot(W,O)
assert det and dot(X,U)==dot(Y,V)==det
assert all(dot(a,b)==0 for a,b in ((O,U),(O,V),(X,V),(Y,U),(X,W),(Y,W)))
print('O,X,Y',O,X,Y,'det',det)
print('Rows for g1,g2,h',U,V,W)

def values(t,k):
    d=1+t*t
    u,v=F(1-t*t,d),F(2*t,d)
    for _ in range(k):u,v=-v,u
    A=radial(u,v)
    R=F(1,2)
    h=sum(dot(z,W)*R**i for i,z in enumerate(A))/det
    q=[(u*dot(z,U)+v*dot(z,V))*R**(i-1)/det for i,z in enumerate(A) if i]
    assert q[0]==1
    return tuple(t*d**5 for t in (-h,1+q[1]/3,1+(2*q[1]+q[2])/3,sum(q)))

def bernstein(c,m,i):
    # Bernstein coefficients on [i/m,(i+1)/m]
    n=len(c)-1
    p=[sum(c[j]*comb(j,k)*i**(j-k)/m**j for j in range(k,n+1)) for k in range(n+1)]
    return [sum(p[j]*F(comb(k,j),comb(n,j)) for j in range(k+1)) for k in range(n+1)]

polys=[[power(c) for c in zip(*(values(t,k) for t in range(11)))] for k in range(4)]
for m in (1,2,4,8,16):
    mins=[]
    for j in range(4):
        mins.append(min(min(bernstein(Q[j],m,i)) for Q in polys for i in range(m)))
    print('subdivisions',m,'minima',*mins)
    if min(mins)>0:break
assert min(mins)>0
assert __debug__

# Verify the separate quintic example.
R=[(0,1),(1,3),(2,1),(2,3),(3,4),(4,3),(4,4)]
C=(-3,4,3,3,-12,-7,12)
G=[(1,u,v,u*u,u*v,v*v) for u,v in R]
from math import prod
det6=sum((-1)**sum(p[j]<p[i] for i in range(6) for j in range(i+1,6))*prod(G[i][p[i]] for i in range(6)) for p in permutations(range(6)))
assert det6==-144
assert all(dot(row,C)==0 for row in zip(*G))
def dp(x):
    return prod(x-i for i in range(5) if i!=x)
def endpoint(l,k):
    return sum(F(dp(l)*w,k-v) for (u,v),w in zip(R,C) if u==l and v!=k),sum(F(dp(k)*w,l-u) for (u,v),w in zip(R,C) if v==k and u!=l)
assert endpoint(2,2)==(0,0)
assert endpoint(4,1)==(-12,F(-9,2))
assert endpoint(4,2)==(24,0)
print("quintic determinant, weights and three endpoint formulas verified")

# Separate direct rank and support checks on the rational example sets.
def rank(M):
    A=[list(row) for row in M]
    r=0
    for j in range(len(A[0])):
        pivot=next((i for i in range(r,len(A)) if A[i][j]),None)
        if pivot is None:continue
        A[r],A[pivot]=A[pivot],A[r]
        t=A[r][j]
        A[r]=[F(x,t) for x in A[r]]
        for i in range(r+1,len(A)):
            u=A[i][j]
            if u:A[i]=[x-u*y for x,y in zip(A[i],A[r])]
        r+=1
    return r
for D in (4,5,6,8):
    if D==4:
        nodes=[(0,2),(0,5),(1,0),(1,1),(1,3),(2,0),(2,1),(2,2),(2,3),(3,1),(4,0),(4,1)]
        assert all(forms(x,y)==(0,0,0) for x,y in nodes)
        assert det==F(-800415,4194304)
    elif D==5:
        nodes=[(i,j) for i in range(D) for j in range(D) if (i,j) not in R]
    else:
        def h(i,j):
            a=comb(i+j-1,D) if i+j else 1
            return (D-1)*a-comb(i,D-2)*comb(j,2)-comb(j,D-2)*comb(i,2)
        nodes=[(i,j) for i in range(D) for j in range(D) if not h(i,j)]
        assert h(D-2,2)<0<h(D-2,3)
    assert len(set(nodes))==comb(D+2,2)-3
    assert all(min(i,j)>=0 and i+j<=D+1 for i,j in nodes)
    assert rank([[x**i*y**j for i in range(D+1) for j in range(D+1-i)] for x,y in nodes])==len(nodes)
    print("degree",D,"nodes",len(nodes),"full rank, strictly interior")
