"""Reconstruct the interpolants, test mixed bounds, ranks and defect counts."""
if not __debug__: raise SystemExit('enable assertions')
import math, itertools
from fractions import Fraction as Q
def gauss(matrix,n):
    # Fraction arithmetic, leftmost n columns. Returns pivot count, determinant if square, RREF.
    m=[list(map(Q,row)) for row in matrix]
    det=Q(1)
    k=0
    for j in range(n):
        i=next((i for i in range(k,len(m)) if m[i][j]),None)
        if i is None:continue
        if i!=k:m[i],m[k]=m[k],m[i];det=-det
        v=m[k][j]
        det*=v
        m[k]=[x/v for x in m[k]]
        for i in range(len(m)):
            if i==k or not m[i][j]:continue
            t=m[i][j]
            m[i]=[x-t*y for x,y in zip(m[i],m[k])]
        k+=1
    return k,det if k==n==len(m) else Q(0),m
def rank(m):return gauss(m,len(m[0]))[0]
def mod(x,p):return (x.numerator*pow(x.denominator,-1,p))%p
def detmod(m,p):
    a=[[mod(x,p) for x in row] for row in m]
    det=1
    for j in range(len(a)):
        i=next(i for i in range(j,len(a)) if a[i][j])
        if i!=j:a[i],a[j]=a[j],a[i];det=-det
        t=a[j][j]
        det=det*t%p
        inv=pow(t,-1,p)
        for i in range(j+1,len(a)):
            c=a[i][j]*inv%p
            a[i]=[(x-c*y)%p for x,y in zip(a[i],a[j])]
    return det
# Five cyclic lines. Exact rank test for cubic multiples, and the coefficient norms.
eps=Q(1,10**9)
e=lambda i:[Q((j-i)%5==0) for j in range(5)]
def H(x,i):
    a,b,c,d,g=[x[(i+j)%5] for j in (0,1,2,3,4)]
    return a*a/2+Q(17,12)*a*b+b*b-5*d*d-Q(31,24)*g*a+Q(31,12)*b*c
def F(x,i):return x[(i-1)%5]*x[(i+2)%5]
def m(x):return [t*t for t in x]+[t*x[(i+1)%5] for i,t in enumerate(x)]
pts=[]
for i in range(5):
    for t,scale,expected in [(Q(-2,3),36,[36*10**9,-24*10**9,80,-39,-270]),(Q(-3,4),48,[48*10**9,-36*10**9,135,-60,-320])]:
        P=[e(i)[k]+t*e(i+1)[k] for k in range(5)]
        assert H(P,i)==0 and H(P,i-1)-t*H(P,i+1)==0
        X=[v+eps*(5/t*e(i-1)[k]+5*t*t*e(i+2)[k]-H(P,i+1)*e(i-2)[k]) for k,v in enumerate(P)]
        pts.append([v*scale/eps for v in X])
        assert pts[-1]==expected[-i:]+expected[:-i]
        assert max(abs(v/sum(X)) for v in X)<5
M=[m(x) for x in pts]
assert detmod(M,13)==5
rk,_,red=gauss([m(x)+[-F(x,i) for i in range(5)] for x in pts],10)
assert rk==10
def fs(x,i):return F(x,i)+sum(v*row[10+i] for row,v in zip(red,m(x)))
def quad(fn,i):
    sq=[fn(e(j),i) for j in range(5)]
    out={(j,j):v for j,v in enumerate(sq)}
    for j,k in itertools.combinations(range(5),2):
        out[j,k]=fn([v+w for v,w in zip(e(j),e(k))],i)-sq[j]-sq[k]
    return out
all3=list(itertools.combinations_with_replacement(range(5),3))
rows=[]
for i in range(5):
    r0=quad(lambda x,i:(fs(x,i)-F(x,i)-eps*H(x,i))/eps**2,i)
    assert sum(map(abs,r0.values()))<200000
    if not i: print('Actual l1(R_0) at epsilon=1e-9, rounded up',math.ceil(sum(map(abs,r0.values()))))
    coeff=quad(fs,i)
    for k in range(5):
        row=[0]*35
        for t,v in coeff.items():row[all3.index(tuple(sorted((*t,k))))]=v
        rows.append(row)
assert rank(rows)==25
print('Five lines e=1e-9, rows, determinant mod 13 = 5, cubic rank exactly 25 passed')
# Mixed directions. Check strict numerical steps from scalar envelopes.
d0=Q(1,1000); A=Q(57,512)
h1=Q(1,2)+Q(17,12)+1+5+Q(31,24)+Q(31,12)
assert h1*(2+eps*300/d0)<24 and h1+200000*eps<13
assert 73/(1-73*200*eps)<74
assert Q(17,16)/(A-Q(1,16))<22
assert 23*(26+600)*eps/d0<1
E=lambda K:(24*K+K*K)*eps/d0+200000*eps
assert E(300)<Q(1,10) and E(23)<Q(13,10000)
assert Q(117,1)/4*eps*32**3<Q(1,1000)
assert 39*eps*32**3<Q(2,1000)
assert (1+Q(17,12)*d0+d0*d0+E(300))/A<10
assert (Q(1,2)+Q(17,12)*d0+d0*d0)*(1-Q(3,2)*d0)>Q(49,100)
assert (1+Q(17,12)*d0+d0*d0/2)*(3*d0-Q(1,128))<Q(-48,10000)
assert 2*(1+d0)*E(23)<Q(3,1000)
assert A-d0>Q(11,100)
assert (26*(1+d0)+Q(3,1000)+Q(46,10))/Q(11,100)+26<305
assert 26*(1+d0)/Q(11,100)+26<263
assert 305/(1-263*eps)<306
print('Selected strict inequalities for the mixed direction and inverse estimates passed')
# Hypersimplex derivative ranks at unperturbed nodes and count in generic perturbations.
for m0 in range(5,14):
    S=list(itertools.combinations(range(m0),2))
    q=lambda t:[1-2*(i in t) for i in range(m0)]
    assert rank([q(t) for t in S])==m0
    assert rank([q(t) for t in S if t==(0,1) or t[0]>1])==m0-1
    assert (1+math.comb(m0-2,2)>=m0)==(m0>=6)
print('Initial hypersimplex ranks and row counts for m = 5..13 passed')
count=0
for n,D in itertools.product(range(2,21),range(2,21)):
    if n+D<6:continue
    s=n*(D-1)
    N=math.comb(n+D,n)-n-1
    coeff=[1]
    for _ in range(n):
        c=[0]*(len(coeff)+D-1)
        for j,t in enumerate(coeff):
            for i in range(D):c[i+j]+=t
        coeff=c
    H=list(itertools.accumulate(coeff))
    assert H[D]==N+1
    c=[H[j]-H[j-D]-N for j in range(D,s)]
    assert c[0]==c[-1]==0 and all(x>0 for x in c[1:-1])
    if s-2>D:assert c[-2]==math.comb(n+D,n-1)-n*(n+1)
    count+=1
print('Certificate combinatorics in',count,'admissible integer pairs 2 <= n,D <= 20 passed')
