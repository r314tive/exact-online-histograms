"""Finite bridge checks between the two optimal endpoint tables.
Uses only their JSON data, no generator. Run python3 -IBS segment.py.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cwr, product, combinations
import os,json,sys,platform
from collections import Counter
assert __debug__
print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
base=Path(__file__).resolve().parent
A=tuple(range(5));I=A[1:]
Y=list(cwr(A,5)); X=list(cwr(A,4))
P=list(product(I,I))
idx={(u,c):Y.index(tuple(sorted((*u,c))))for u,c in product(X,A)}
def read(file):
    root,mid,last=json.loads((base/(file+'.json')).read_text())['layers']
    axes=json.loads((base/(file+'-axes.json')).read_text())
    tr=[{}for _ in last]
    for s,row in enumerate(mid):
        for b,z in enumerate([row['next_skip'],*row['next_read']],-1):
            for l,w in z.items():tr[int(l)][s,b]=Q(w)
    T=[(r['skip'],r['read'])for r in mid]
    ret={l:{k:Counter({(c,int(y)):Q(v) for c,z in enumerate([row['skip'],*row['read']],-1)
               for y,v in z.items()}) for k in P}for l,row in enumerate(last)}
    for _,l,c,y,*x in axes:
        for i,j in P:ret[l][i,j][c,y]+=Q(x[i-1])+Q(x[3+j])
    return root,T,tr,ret
f0,t0,u0,z0=read('flat')
f1,t1,u1,z1=read('../read-one/skip')
assert f0==f1 and t0==t1
assert set(z0)==set(z1)==set(range(187))
changed=[]
for l in z0:
    if z0[l]!=z1[l]:
        changed.append(l)
        assert set(u0[l])==set(u1[l])
        assert {u0[l][z]/u1[l][z]for z in u0[l]}=={{170:Q(11,10),186:Q(12,13)}.get(l,Q(1))}
    for v in X:
        allowed=set(A)
        for t in (z0[l],z1[l]):
            for d in t.values():
                vals=[d[c,idx[v,c]]for c in A]
                allowed.intersection_update(c for c,x in enumerate(vals)if x==min(vals))
        assert allowed
print('PASS first layer and seventh-stop laws common, proportional columns for',changed)
print('PASS 13090 simultaneous old-part minima over 32 corners')
def observed(d,c):
    out=Counter()
    for (b,y),w in d.items():
        if b in (-1,c):out[y]+=w
    return out
def TV(data):
    mp=mq=ml=0
    for c in A:
        vv={k:observed(d,c)for k,d in data.items()}
        for k,r in combinations(P,2):
            val=sum((vv[k]-vv[r]).values())
            ml=max(ml,val)
            if k[1]==r[1]:mp=max(mp,val)
            if k[0]==r[0]:mq=max(mq,val)
    return mp,mq,ml
for delta,z,T in [(Q(0),z0,u0),(Q(1,3),z1,u1)]:
    weights=[Q(33,4)-Q(9,4)*delta,Q(45,4),Q(45,4),Q(45,4),9+Q(9,4)*delta]
    for ix,(l,k,i) in enumerate([(170,44,1),(175,33,2),(180,26,3),(185,20,4),(186,44,1)]):
        m=weights[ix]
        assert T[l][k,0]*Q(123,2)==m
        assert set(T[l])=={(k,0)}|({(45,-1)} if l==186 else {(k+1,j)for j in I if j!=i})
        assert all(w*69==m for (s,b),w in T[l].items()if s!=k)
        ui=tuple(c for c in A if c!=i)
        y=idx[ui,0]
        for (p,q),row in z[l].items():
            S=row[-1,y]*m
            U=min(row[c,idx[ui,c]]for c in A)*m
            valS=[m-3+delta*(p!=1),m-3,(3+18*delta)/8,(9-18*delta)/8,1+Q(5,4)*delta+delta*(p==1)][ix]
            valU=[0,0,(47-18*delta)/8,(41+18*delta)/8,4][ix]
            assert S==valS and U==valU
        tp,tq,tl=TV(z[l])
        assert tp==tl==Q(2,9) and tq==0
        assert m*tp==[Q(11,6)-delta/2,Q(5,2),Q(5,2),Q(5,2),2+delta/2][ix]
    for l in (167,172,177,182):
        assert len(T[l])==1
        m=sum(T[l].values())*Q(123,2)
        tp,tq,tl=TV(z[l])
        assert tp==0 and tq==tl and m*tq==Q(3,4)
        assert m==(Q(81,4) if l==167 else Q(105,4))
    for l in range(187):
        if l not in (167,172,177,182,170,175,180,185,186):
            tp,tq,tl=TV(z[l])
            assert tp+tq<Q(2,9) and tq<=Q(1,60)
    print('PASS delta',delta,'weights',*weights,'S and U on all 16 corners, TV and q weights')
print('PASS weighted interpolation and constant transfers have all required finite premises')
