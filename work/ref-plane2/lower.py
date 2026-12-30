"""Independent exact obstruction. No Sturm, symbolic libraries or source certificates."""
from math import comb, factorial, gcd, prod
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

def product1(c, a, b):
    return [a*u+b*v for u,v in zip(c+[0],[0]+c)]

def opposite(c):
    return max(c)>0 and min(c)<0

def unisign(c,k=0):
    global maxdepth
    if not any(c):
        return False
    if not opposite(c):
        maxdepth=max(maxdepth,k)
        return True
    if k==MAX:
        return False
    if c[0]*c[-1]<0:
        return False
    a,b=[],[]
    while c:
        a.append(c[0] << (len(c)-1))
        b.append(c[-1] << (len(c)-1))
        c=[u+v for u,v in zip(c,c[1:])]
    return a[-1]!=0 and unisign(a,k+1) and unisign(b[::-1],k+1)

@lru_cache(None)
def on_edge(index,U,V):
    # Ordinary Bernstein coefficients, scaled by D! * D!.
    c=[factorial(D)//prod(factorial(i) for i in index)]
    for i,x,y in zip(index,U,V):
        for j in range(i):
            c=product1(c,x-j,y-j)
    return tuple(z*(factorial(D)//comb(D,i)) for i,z in enumerate(c))

def pieces(A,B,C):
    # C should vanish. Do NOT assume the other two guaranteed nonzero.
    for j in range(3):
        for t in range(C[j]):
            X=[[None]*3 for _ in range(D-t+3)]
            for k,pt in enumerate(X,-1):
                pt[j],pt[(j+1)%3],pt[(j+2)%3]=t,k,D-t-k
            for u,v in zip(map(tuple,X),map(tuple,X[1:])):
                ca,cb=on_edge(A,u,v),on_edge(B,u,v)
                if any(ca) and any(cb):
                    yield ca,cb

def no_ratio(rows,r):
    p,q=r
    for a,b in rows:
        c=[q*y-p*x for x,y in zip(a,b)]
        if (not c[0] and a[0]) or (not c[-1] and a[-1]) or not unisign(c):
            return False
    return True

def zero_mask(indices):
    result={i:0 for i in indices}
    for t,P in enumerate((p for p in Vext if -1 in p)):
        for S in indices:
            if any(0<=x<k for x,k in zip(P,S)):
                result[S]|=1<<t
    return result

def orbit(S):
    return min(tuple(sorted(tuple(x[i] for i in p) for x in S)) for p in permutations(range(3)))

def detect(S):
    if any(all(v) for v in zip(*S)):
        return 'coordinate'
    if m[S[0]] & m[S[1]] & m[S[2]]:
        return 'boundary'
    if any(all(w<=max(u,v) for w,u,v in zip(C,A,B)) for C,A,B in permutations(S)):
        return 'dominated'
    surf.add(orbit(S))
    paths=[list(pieces(S[i-2],S[i-1],S[i])) for i in range(3)]
    for r in ratios:
        for i,path in enumerate(paths):
            if no_ratio(path,r):
                if orbit(S)==S:
                    print('certificate',D,S,'zero',i,'ratio',r)
                return 'edge'
    remain.add(orbit(S))
    return 'unresolved'

assert __debug__
ratios=sorted(((p,q) for q in range(1,9) for p in range(-8,9) if p and gcd(p,q)==1),key=lambda t:(max(abs(t[0]),t[1]),t))
MAX=8
for D in (4,5,6,8):
    maxdepth=0
    Vext=[(x,y,D-x-y) for x in range(-1,D+3) for y in range(-1,D-x+2)]
    V=[p for p in Vext if min(p)>=0]
    assert len(V)==comb(D+2,2)
    assert len(Vext)==comb(D+5,2)
    m=zero_mask(V)
    surf=set()
    remain=set()
    totals=Counter(detect(S) for S in combinations(V,3))
    assert sum(totals.values())==comb(comb(D+2,2),3)
    print('degree',D,'total',sum(totals.values()),dict(totals),'after filters, orbits',len(surf),'max subdivision depth',maxdepth)
    print('remaining',sorted(remain))
    assert not remain if D!=8 else sorted(remain)==[((0,0,8),(0,7,1),(7,1,0)),((0,1,7),(1,7,0),(7,0,1))]
