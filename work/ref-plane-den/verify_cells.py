"""Exact positive-octant cone cover. Run from this directory with nice -n 15 python3 -IBS verify_cells.py."""
from fractions import Fraction
from itertools import product
from math import comb, gcd, prod

def cells(D, pure):
    m = D-1 if pure else D-2
    C = [comb(m,k) for k in range(m+1)]
    cand = list(range(m+1)) if pure else sorted(
        set(range(7)) | set(range(D//3-4,D//3+6)) | set(range(D-7,D)))
    for e in (1,-1):
        for i,j in product(cand,repeat=2):
            k = D-e-i-j
            h = i,j,k
            if any(not 0<=z<=m or (not pure and not 0<=z+e<=m) for z in h):
                continue
            signs = (-1)**(i+j),(-1)**(i+k)
            rows = []
            for t in range(3):
                v = tuple(z+e*(l==t) for l,z in enumerate(h))
                if pure and not 0<=v[t]<=m:
                    rows.append((-1,-1,-1))  # nonzero axis vertex in target
                    continue
                q = (1,1,1) if pure else v[1:]+v[:1]
                row = tuple((1 if l==t else -1)*C[v[l]]*q[(l+1)%3]*q[(l+2)%3] for l in range(3))
                assert max(map(abs,row))>0
                rows.append(row)
            yield signs,rows

def dot(x,r):
    return x[0]*r[0] + x[1]*r[1] + x[2]*r[2]

def norm(x):
    d = gcd(*x)
    return tuple(v//d for v in x)

def clip(P,r,sign):
    """Intersection of a closed polygon (possibly segment or point) with sign*r >= 0."""
    S = []
    U = P[-1]
    a = sign*dot(U,r)
    for V in P:
        b = sign*dot(V,r)
        if a*b<0:
            C = norm(tuple(abs(a)*v+abs(b)*u for u,v in zip(U,V)))
            if C not in S: S.append(C)
        if b>=0 and V not in S: S.append(V)
        a,U = b,V
    # S has a strictly positive point iff each coordinate occurs positively somewhere.
    return S if S and all(map(max,zip(*S))) else []

def center(P):
    d = prod(sum(p) for p in P)
    return norm(tuple(sum(v*(d//sum(p)) for p,v in zip(P,vs)) for vs in zip(*P)))

def region(rows,c):
    signs = [dot(c,r) for r in rows]
    if 0 in signs or sum(v>0 for v in signs)==1: return None
    return [r if v>0 else tuple(-x for x in r) for v,r in zip(signs,rows)]

def score(P,R,c):
    # Approximation selects which eligible three halfspaces to try first.
    # It never discards any part of a polygon or changes the exact acceptance test.
    return (min(min(dot(p,r)/(sum(p)*max(map(abs,r))) for p in P) for r in R),
            min(dot(c,r)/(sum(c)*max(map(abs,r))) for r in R))

def cover(paths,extra):
    tasks = [[(1,0,0),(0,1,0),(0,0,1)]]
    count = 0
    while tasks:
        count += 1
        assert count<10000
        P = tasks.pop()
        if any(all(dot(p,r)>=0 for p in P for r in cone) for cone in extra):
            continue
        c = center(P)
        assert min(c)>0
        key = None
        for rows in paths:
            R = region(rows,c)
            if R is None: continue
            j = score(P,R,c)
            if key is None or j>key: key,best = j,R
            if j[0]>0: break
        assert key is not None, (P,c)
        # Discard only the open intersection of all three strict inequalities.
        # Every equality face goes to (at least) one recursive task.
        for r in best:
            S = clip(P,r,-1)
            if S: tasks.append(S)
            P = clip(P,r,1)
    return count

def special(D,s):
    if D not in (7,9):return []
    if s==(1,1):
        xyz=[(5,1,1),(1,5,1),(1,1,5)] if D==7 else []
        cones=[]
    else:
        xyz=[(1,9,1)] if D==7 else []
        cones=[[(1,-(2*D+1),0),(1,0,-(2*D+1))],[(0,-(2*D+1),1),(-(2*D+1),0,1)]]
    for x,y,z in xyz:
        V=[(y,-x,0),(z,0,-x)]
        cones.append(V+[tuple(-t for t in r) for r in V])
    return cones

def check(D):
    pure=D in (7,9)
    paths=list(cells(D,pure))
    now=[]
    for s in ((1,1),(-1,1)):
        try: now.append(cover([R for t,R in paths if t==s],special(D,s)))
        except AssertionError as err:
            print("FAILED",D,s,err,flush=True)
            raise
    if not pure:
        def ts(K):
            return {Fraction((D-K)*comb(D-2,i),(K-i)*comb(D-2,K-i)) for i in range(K)}
        for K in (3,4): assert not ts(K)&ts(K+2)
    return now

if __name__=="__main__":
    assert __debug__
    for D in (7,9,*range(10,1000)):
        print(D,*check(D),flush=True)
