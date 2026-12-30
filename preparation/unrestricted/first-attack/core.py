"""Direct reconstruction from histograms and the prescribed prefix. No LP inputs."""
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
from itertools import combinations as choose, combinations_with_replacement as cwr, permutations, product
from fractions import Fraction as D
from math import comb, gcd, lcm, factorial, prod
import os, platform, sys, json, hashlib
if not __debug__: raise RuntimeError("Enable assertions")
print(sys.version, platform.platform(), 'nice',os.nice(0) if hasattr(os,'nice') else 'n/a', flush=True)
HERE=Path(__file__).resolve().parent
SRC=HERE.parent
def unique(pairs):
    d=dict(pairs)
    assert len(d)==len(pairs)
    return d
def load(path):
    b=path.read_bytes()
    print(path.name,hashlib.sha256(b).hexdigest(),flush=True)
    return json.loads(b,object_pairs_hook=unique)
A=tuple(range(5));I=A[1:]
Y=tuple(cwr(A,5)); X=tuple(cwr(A,4))
U={i:tuple(j for j in A if j!=i) for i in A}
T={i:(0,0,0,i) for i in I}
V=lambda i,j:(0,0,*sorted(set(I)-{i,j}))
K=dict(zip(I,(44,33,26,20)))
M=lambda i:(K[i],-1)
N=lambda i:(K[i],0)
P=lambda i:(K[i]+1,0)
Q=lambda i:(K[i]+1,i)
R=lambda i:(K[i]+1,1+i%4)
alpha=D(123,112);beta=D(69,56)
def mult(x):return factorial(len(x))//prod(factorial(n) for n in Counter(x).values())
def canon(t):return tuple(sorted(t))
@cache
def law(z):
    # The additional old tuple common to all five incoming letters is U_c at c.
    a=Counter(choose(z,5));d=Counter(choose(z,4))
    phi=min(d[U[c]] for c in A)
    if phi:a[A]+=phi
    law={(-1,v):n for v,n in a.items()}
    for c in A:
        for v,n in d.items():
            val=n-phi*int(v==U[c]); assert val>=0
            if val:law[c,v]=val
    return law,sum(d.values())-5*phi
def profile(w,b):
    # 3d=constant + sum linear terms. Last symbol kept ordered.
    if len(set(w))==5:
        j=next(c for c in A if w.count(c)==2)
        if j==0:return (68 if b==0 else 12),{}
        return (0 if b!=j else 32 if w[-1] in (0,j) else 16),{}
    t=w.count(0)
    if len(set(w))==4 and t>=2:
        i=next(i for i in I if i not in w)
        return t*(8 if b==0 else D(7,2) if b==i else 4),{('p',i):4*t,('q',i):t*int(b==0)}
    return 0,{}
def mu(z,c):
    x=Counter()
    for part in (z['next_skip'],z['next_read'][c]):
        for i,k in part.items(): x[int(i)]+=672*D(k)
    assert sum(x.values())==672 and min(x.values())>0 and all(t.denominator==1 for t in x.values())
    return tuple(sorted((i,m.numerator)for i,m in x.items()))
doc=load(SRC.parent/'exact'/'data'/'machine179.json')
prefix=[((*x,c),mu(r,c),mult(x))for x,r in zip(Y,doc['layers'][0],strict=True)for c in A]
groups=Counter()
dmap={}
for w,dist,count in prefix:
    for b in A:
        k=(b,canon((*w,b)),dist)
        groups[k]+=count
        assert dmap.setdefault(k,profile(w,b))==profile(w,b)
assert len(groups)==1070 and sum(groups.values())==5**7
def supports():
    possible={};prune=defaultdict(set)
    for k in groups:
        b,z,dist=k;cells,best=law(z)
        can=set(cells)
        if dmap[k]==(0,{}):
            zero={(c,v)for (c,v) in cells if c>=0 and cells[c,v]==min(cells.get((t,v),0)for t in A)}
        else:zero=set()
        for s,w in dist:
            for a in [-1,b]:
                possible[s,a]=possible.get((s,a),can)&can
                prune[s,a]|=zero
    for ab,d in possible.items():
        d.update([(-2,v)for v in X if all((c,v) in d for c in A)])
    return possible,prune
