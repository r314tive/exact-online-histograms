"""Small exact checks for the quota polyhedron and local row reduction."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations as choose, product
import json, os, platform, sys
if not __debug__:
    raise SystemExit('python3 -IBS geometry.py')
print(platform.platform(), platform.machine(), sys.version.split()[0], 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
def rank_solution(rows,d):
    a=[list(map(Q,v)) for v in rows]
    r=0
    for j in range(d):
        i=next((k for k in range(r,len(a)) if a[k][j]),None)
        if i is None:continue
        a[r],a[i]=a[i],a[r]
        a[r]=[t/a[r][j] for t in a[r]]
        for k in range(len(a)):
            if k!=r:
                coef=a[k][j]
                a[k]=[x-coef*y for x,y in zip(a[k],a[r],strict=True)]
        r+=1
    return r,tuple(t[-1] for t in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def verify(ineq,expect):
    d=len(ineq[0])-1
    vertices=set()
    for block in choose(ineq,d):
        rank,v=rank_solution(block,d)
        if rank==d and all(dot(row[:-1],v)>=row[-1] for row in ineq):
            vertices.add(v)
    assert vertices==expect
    assert all(min(row[:-1])>=0 for row in ineq)
    rays=[tuple(int(i==j) for j in range(d)) for i in range(d)]
    assert set(rays)<={row[:-1] for row in ineq}  # recession cone is the orthant
    for row in ineq:
        on=[v+(1,) for v in vertices if dot(row[:-1],v)==row[-1]]
        on.extend(r+(0,) for r in rays if dot(row[:-1],r)==0)
        assert rank_solution(on,d+1)[0]==d
    print('PASS dimension',d,'vertices',sorted(expect),'facets',len(ineq),'rays',rays)
verify([(1,0,0,0),(0,1,0,0),(0,0,1,14),(1,0,1,18),(0,1,1,17),(0,2,1,18),(1,1,1,19)],
       {(4,3,14),(2,1,16),(1,0,18),(0,1,18),(0,0,19)})
verify([(1,0,0),(0,1,14),(1,1,19),(1,2,35)],{(0,19),(3,16),(7,14)})
# Integer epigraph is upward closed in all three budgets. Check a generating box.
minima={(s,b,p) for s,b,p in product(range(5),range(4),range(14,20))
        if p+s>=18 and p+b>=17 and p+2*b>=18 and p+s+b>=19}
lower={t for t in minima if not any(t!=v and all(x<=y for x,y in zip(v,t)) for v in minima)}
assert lower=={(0,0,19),(1,0,18),(0,1,18),(1,1,17),(2,1,16),(3,2,15),(4,3,14)}
for s,b in product(range(5),range(4)):
    assert min(p for x,y,p in minima if s==x and b==y)==(max(18,19-s) if b==0 else max(18-s,17-b,14))
print('PASS minimal integer quota triples',sorted(lower))
U=Path(__file__).resolve().parents[1]
table=json.loads((U/'refute180/step186/static187.json').read_bytes())['layers'][1]
def row(k,c):
    law=table[k]['next_skip'] if c==-1 else table[k]['next_read'][c]
    return {int(l):Q(x) for l,x in law.items()}
units={126,127,128,129,130,131,134,135,137,139,20,21,23,29}
for k in (44,33,26,20):
    assert set(row(k+2,0))<=units
    assert sum(row(k+1,-1).values())*69==24
    assert all(sum(row(k+1,c).values())*69==45 for c in range(5))
    print('fixed auxiliary',k+2,'uses',sorted(row(k+2,0)))
for j in [2,3,4]:
    r=row(45,j)
    assert r[170]*69==2 and all(l<162 for l in set(r)-{170})
assert row(45,-1)=={186:Q(24,69)} and row(46,0)[29]*Q(45,2)==9
print('PASS unchanged h mass, first-star supply and direct auxiliary cancellation inputs')
