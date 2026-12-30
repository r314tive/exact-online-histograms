"""Reconstruct the first 166 normalized response rows directly from the formulas."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations_with_replacement
import sys
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from prescribed import A,I,Y,U,y,w,asdoc,mix,sec,family
from emit import short
def initial(centers):
    rows=[]
    groups=[]
    for i,r in enumerate(centers,1):
        x,l=sorted(set(I)-{i,r})
        groups.append({w(i,i,x,l),w(0,i,i,x),w(0,i,i,l)})
    merged=set.union(*groups)
    assert len(merged)==12
    bare={y(i,r)for i,r in enumerate(centers,1)}
    for t in Y:
        r=Counter({(-1,t):1})
        for j in range(5):
            v=t[:j]+t[j+1:]
            if len(set(v))<3 or(v in merged and t not in bare):
                r[-2,v]+=Q(1,3)
        rows.append(r)
    for v in combinations_with_replacement(A,4):
        if len(set(v))>=3 and v not in merged:rows.append(Counter({(-2,v):1}))
    for group in groups:rows.append(Counter({(-2,v):1 for v in group}))
    assert len(rows)==153
    def output(i):
        return {U[j]:Q(1,4)for j in U[1]}if i==1 else {U[1]:Q(1)}
    for i in A:
        rr=Counter({(c,U[i]):1 for c in A if c!=i})
        for v,t in output(i).items():rr[i,v]=t
        rows.append(rr)
    uniform=Counter({(c,U[j]):1 for c in A for j in A if c!=j})
    for i,r in enumerate(centers,1):
        rr=Counter({(-1,y(i,h)):1 for h in U[i]if h!=r})
        if i==1:rr=mix((1,rr),(Q(2,9),uniform),(-Q(2,9),rows[154]))
        rows.append(rr)
    for i,r in enumerate(centers,1):
        rr=Counter({(-1,y(i,h)):1 for h in U[i]if h!=r})
        for c in A:
            for v,t in (output(i)if c==i else {U[c]:1}).items():rr[c,v]+=Q(4,9)*t
        rows.append(rr)
    assert len(rows)==166
    return [asdoc(mix((Q(1),r)))for r in rows]
for name in ['one186','static187',*short]:
    centers=(2,1,4,3)if name in short else (2,1,1,1)
    doc,ax,which=family(name)
    assert min(which)>=166
    assert doc['layers'][2][:166]==initial(centers)
    rr=doc['layers'][1][45]['next_skip']
    if name in ('one186','static187'):
        assert sum(map(Q,rr.values()))==Q(8,23)
        for v in rr:
            t=doc['layers'][2][int(v)]
            assert set(t['skip'])<={'29'}
    print('PASS',name,'first 166 rows exactly match the grouped formulas',centers)
