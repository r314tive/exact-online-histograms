"""Exact rank checks for the examples in the product profiles section, Python 3 standard library."""
if not __debug__: raise SystemExit('enable assertions')
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import comb, gcd, lcm, prod
import platform, sys


def add(a,b):
    c=dict(a)
    for k,v in b.items():
        c[k]=c.get(k,0)+v
        if not c[k]: del c[k]
    return c


def mul(a,b):
    c={}
    for i,f in a.items():
        for j,g in b.items():
            k=tuple(x+y for x,y in zip(i,j))
            c[k]=c.get(k,0)+f*g
            if not c[k]: del c[k]
    return c


class Poly(dict):
    def aspoly(self,b):
        if isinstance(b,Poly): return b
        return Poly({(0,)*n:b}) if b else Poly()

    def __add__(self,b): return Poly(add(self,self.aspoly(b)))
    def __mul__(self,b): return Poly(mul(self,self.aspoly(b)))
    def __sub__(self,b): return self+b*(-1)
    def __rsub__(self,b): return -1*self+b
    __radd__=__add__
    __rmul__=__mul__

    def at(self,p):
        return sum(f*prod(x**e for x,e in zip(p,i)) for i,f in self.items())


def mon(n,d):
    if n==0:
        yield ()
    else:
        for i in range(d+1):
            for rest in mon(n-1,d-i):
                yield (i,)+rest


def rank(rows):
    # Sparse fraction-free elimination over Q, primitive integer pivots.
    piv={}
    for row in rows:
        den=lcm(*(x.denominator for x in row.values()))
        v={i:int(x*den) for i,x in row.items() if x}
        while v:
            c=min(v)
            if c not in piv:
                g=reduce(gcd,v.values())
                piv[c]={k:a//g for k,a in v.items()}
                break
            u=piv[c]
            g=gcd(u[c],v[c])
            v=add({k:a*(u[c]//g) for k,a in v.items()},
                  {k:-a*(v[c]//g) for k,a in u.items()})
    return len(piv)


def vars_(num):
    global n
    n=num
    return [Poly({tuple(int(i==j) for j in range(n)):1}) for i in range(n)]


def grid(n,D):
    gridpts=[p for p in product(range(D),repeat=n) if 1<=sum(p)<=D]
    us=vars_(n)
    V=[prod(u-j for j in range(D)) for u in us]
    V+=[prod(sum(us)-j for j in range(1,D+1))]
    return gridpts,V


def check(title,n,D,X,V,expected=None):
    s=n*(D-1)
    m=comb(n+D,n)-n-1
    assert len(X)==len(set(X))==m
    r=rank({i:prod(x**e for x,e in zip(p,i)) for i in mon(n,D)} for p in X)
    assert r==m and len(V)==rank(V)==n+1
    assert all(max(map(sum,f))<=D and all(f.at(p)==0 for p in X) for f in V)
    H=lambda d:sum(sum(i)<=d for i in product(range(D),repeat=n))
    ds=[]; rs=[]; baseline=[]
    end=s+1 if n<=3 else s
    for L in range(D,end+1):
        a=rank(mul(f,{i:1}) for f in V for i in mon(n,L-D))
        rs.append(a)
        ds.append(comb(n+L,n)-m-a)
        baseline.append(H(L)-H(L-D)-m if L<s else 0)
    print(f'{title} n={n} D={D} m=rank={r} L={D}..{end} products={rs} delta={ds} min={baseline}')
    assert ds==(baseline if expected is None else expected)


print(platform.system(),platform.release(),platform.machine(),sys.version.split()[0])
for n,D in [(2,4),(2,5),(2,6),(2,7),(3,3),(4,2),(5,2)]:
    check('simple grid',n,D,*grid(n,D))

x,y=vars_(2)
for double in (False,True):
    c=(lambda t:3*t-2) if double else (lambda t:0)
    X=[(i,j) for j in [2,3] for i in [1,2,3,c(j)]]+[(i,1) for i in (1,2,3)]+[(3,0)]
    V=[(x-c(y))*(x-1)*(x-2)*(x-3),y*(y-1)*(y-2)*(y-3),(x-3)*(y-1)*(y-2)*(y-3)]
    if not double:
        assert all(f.at((0,1))==0 for f in V) and all(i+4*j-4!=0 for i,j in X)
    check('one double' if double else 'one extra',2,4,X,V,[0,1,1,1])

Y,W=grid(2,3)
X=[(-1,j) for j in range(5)]+Y
check('whole line',2,4,X,[(x+1)*f for f in W],[0,1,2,3])

x,y=vars_(2)
C=(x-1)*(x-2)*(x-3); G=(y-1)*(y-2)*(y-3); T=(y-4)*(y-5)*(y-6)
h=Q(1,32)*(45*y*(7-y)-442)
assert [h.at((0,j)) for j in range(1,7)]==[Q(i,16) for i in (-86,4,49,49,4,-86)]
A=(x-1)*(x-2)*((x-Q(10,3))*(x-Q(11,3))*((x-5)*(x-5)-h)-Q(5,144)*G)
X=[(a,b) for a in [1,2,Q(10,3),Q(11,3)] for b in (1,2,3)]
X+=[(5+i*e,j) for j,e in ((2,Q(1,2)),(3,Q(7,4))) for i in (-1,1)]
X+=[(i,j) for i in (1,2,3) for j in (4,5,6)]
check('extra conjugate pair',2,6,X,[A,C*G,G*T],[0,2,2,2,2,2])

# Independent check of the shape, positivity and reflection of the formula.
pairs=0
for n in range(2,25):
    for D in range(2,25):
        if n+D<6: continue
        s=n*(D-1); m=comb(n+D,n)-n-1
        h=[1]
        for j in range(n):
            hh=[0]*(len(h)+D-1)
            for i,a in enumerate(h):
                for v in range(D): hh[i+v]+=a
            h=hh
        H=[]; val=0
        for a in h: val+=a; H.append(val)
        assert val==D**n and H[D]==m+1
        ds=[H[L]-H[L-D]-m for L in range(D,s)]
        assert ds==ds[::-1] and ds[0]==0 and all(a>0 for a in ds[1:-1])
        pairs+=1
print('combinatorial pairs',pairs,'PASS')
