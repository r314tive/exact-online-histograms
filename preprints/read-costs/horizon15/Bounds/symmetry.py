"""Independent exact check by S5 compression. No imports from the other checks or stored test matrices."""
from collections import Counter
from itertools import combinations_with_replacement, permutations
from math import gcd, comb
import platform
import sys
import time

assert __debug__
I = tuple(range(5))
GROUP = list(permutations(I))
PARTITIONS = [(5,), (4,1), (3,2), (3,1,1), (2,2,1), (2,1,1,1), (1,1,1,1,1)]
GRIDS = [(6,8), (6,7), (7,8), (7,7), (7,6), (8,7), (8,6), (8,5), (9,6), (9,5)]
FREE = [(8,6), (8,7)]
EXPECTED = [84, 80, 284, 280, 222, 445, 247, 126, 252, 126, 232, 324]
HIST = [[tuple(w.count(i) for i in I) for w in combinations_with_replacement(I,t)] for t in range(10)]

def mul(a,b):
    return tuple(a[i] for i in b)
def inv(a):
    return tuple(a.index(i) for i in I)
def sign(a):
    return (-1)**sum(a[i]>a[j] for i in I for j in I if i<j)
def act(a,v):
    return tuple(v[i] for i in inv(a))

def symmetrizer(part):
    grid = [(i,j) for i,n in enumerate(part) for j in range(n)]
    R = [a for a in GROUP if all(grid[i][0]==grid[a[i]][0] for i in I)]
    C = [a for a in GROUP if all(grid[i][1]==grid[a[i]][1] for i in I)]
    e = {mul(r,c):sign(c) for r in R for c in C}
    assert len(e) == len(R)*len(C)
    e2 = Counter()
    for a,v in e.items():
        for b,w in e.items():
            e2[mul(a,b)] += v*w
    h = e2[I]
    assert h>0 and 120%h == 0
    assert all(e2[a]==h*e.get(a,0) for a in GROUP)
    d = 120//h
    for g in GROUP:
        gi = inv(g)
        for a,v in e.items():
            central[mul(g,mul(a,gi))] += d*d*v
    return e, d, R

def primitive(v):
    k = gcd(*v)
    if k>1:
        return [s//k for s in v]
    return v

def insert(basis, v, cut):
    """Eliminate only first cut entries. Return None if pivot, residual otherwise."""
    for i in range(cut):
        q = v[i]
        if q == 0:
            continue
        if i not in basis:
            basis[i] = primitive(v)
            return
        other = basis[i]
        p = other[i]
        g = gcd(p,q)
        a,b = p//g,q//g
        v = primitive([a*x-b*y for x,y in zip(v,other)])
    return v[cut:]

def rank(rows, cols):
    basis = {}
    for row in rows:
        insert(basis, row[:cols], cols)
        if len(basis) == cols:
            break
    return len(basis)

def compressed(e, reps, t):
    """Pick an exact basis among e applied to unit vectors in the t-th layer."""
    basis = {}
    for v in HIST[t]:
        image = Counter()
        for g,w in e.items():
            image[act(g,v)] += w
        if insert(basis,[image[x] for x in reps[t]],len(reps[t])) is None:
            yield [(k,n) for k,n in image.items() if n]

def blocks(part):
    e,d,R = symmetrizer(part)
    reps = {t:[v for v in HIST[t] if all(v <= tuple(v[i] for i in p) for p in R)] for t in range(10)}
    cols = [list(compressed(e,reps,k)) for k in range(8)]
    width = [sum(map(len,cols[:j])) for j in range(9)]
    size = len(cols[5])
    quotients = {}
    for t in range(6,10):
        lead = {}
        tails = []
        n = min(8,15-t)
        choose = {v:tuple(comb(v,j) for j in range(6)) for v in range(t+1)}
        for x in reps[t]:
            aa,bb,cc,dd,ee = x
            a,b,c,f,g = (choose[u] for u in x)
            row = [sum(m*a[i]*b[j]*c[k]*f[l]*g[o] for (i,j,k,l,o),m in col) for col in cols[5]]
            # The extra observable is the full skip answer 11111.
            # Its first polynomial term drops out under the ordinary quotient.
            for s in range(n):
                unit,rem = divmod(72072,comb(t+s+1,5))
                assert not rem
                for col in cols[s]:
                    acc = 0
                    for (i,j,k,l,o),m in col:
                        p,q,r,u,v = sorted((aa+i,bb+j,cc+k,dd+l,ee+o))
                        acc += m*p*q*r*u
                    row.append(unit*acc)
            residual = insert(lead,row,size)
            if residual is not None:
                tails.append(residual)
        assert len(lead)==size
        quotients[t] = tails
    extra = [rank((row for t in range(6,T+1) for row in quotients[t]),width[L]) for T,L in GRIDS]
    extra += [rank(quotients[t],width[L]) for t,L in FREE]
    return d,size,width[8],extra

if __name__ == '__main__':
    print(platform.system(), platform.release(), platform.machine(), 'Python', sys.version.split()[0])
    start = time.process_time()
    central = Counter()
    total = [0]*len(EXPECTED)
    ordinary = 0
    suffixes = 0
    print('partition, multiplicity, basis for size 5 and size <= 7, projected quotient ranks')
    for partition in PARTITIONS:
        d,b,u,extra = blocks(partition)
        print(partition,d,b,u,extra,flush=True)
        total = [a+d*z for a,z in zip(total,extra)]
        ordinary += d*b
        suffixes += d*u
    assert all(central[g] == (120*120 if g == I else 0) for g in GROUP)
    print('Verified e^2=h e for each partition and sum (120/h)^2 g e g^-1 = 120^2 I over all partitions and g.')
    assert (ordinary,suffixes)==(126,792)
    print('Total quotient ranks',total)
    assert total == EXPECTED
    joint = {(T,L):total[i]+126*(T-3) for i,(T,L) in enumerate(GRIDS)}
    print('Joint ranks',joint)
    print('t=8 only, D=14 and 15:', [126+x for x in total[-2:]])
    for horizon in (14,15):
        seq = [joint[horizon-8,8]]
        for t in range(horizon-7,10):
            seq.append(joint[t,horizon-t]-joint[t-1,horizon-t])
        assert sum(seq)=={14:1065,15:1210}[horizon]
        print('D',horizon,seq,'sum',sum(seq))
    print('PASS CPU seconds',round(time.process_time()-start,3))
