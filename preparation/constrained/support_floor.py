"""Support and rank checks for preserving the augmented branch responses.

M,N,P,Q,R name five kinds of branches per missing letter. A grid vertex
chooses a probability-one entry in each parameter vector. Support unions
and positive incidence follow for every parameter by affinity.
"""
from pathlib import Path
from itertools import combinations,product
from collections import Counter
import runpy
if not __debug__:raise SystemExit('Assertions required')
audit=runpy.run_path(str(Path(__file__).resolve().parents[1]/'paper-review'/'section-audit.py'))
Y,V=audit['Y'],audit['X']
A=tuple(range(5))
I=tuple(range(1,5))
def split(answer):
    row=Counter()
    for (c,t),r in answer.items():
        w=list(Y[t])
        if c>=0:w.remove(c)
        row[c,tuple(w)]=r
    for v,r in audit['lib']['prepared'](answer).items():
        row[5,v]=r
        for c in A:row[c,v]-=r
    assert min(row.values())>=0
    return +row
def cells(row):
    return [frozenset(v for (c,v) in row if c==a) for a in A]
def extras(w):
    # Residual coordinates outside U.
    return {v for cell in w for v in cell if len(set(v))!=4}
def common(u,v):
    return all(x & y for x,y in zip(u,v,strict=True))
def edge(i,j):
    return (0,0)+tuple(x for x in I if x not in (i,j))
def little(i):return tuple(x for x in A if x!=i)
def check():
    tx,z=audit['parse'](audit['load']('constrained/affine197.json'),197)
    axes=audit['read_axes'](197,tx,z)
    special={}
    for i,k in zip(I,(45,34,27,21),strict=True):
        special['M',i]=[(k-1,-1)]
        special['N',i]=[(k-1,0)]
        special['P',i]=[(k,0)]
        special['Q',i]=[(k,i)]
        special['R',i]=[(k,b) for b in I if b!=i]
    keys={x for seq in special.values() for x in seq}
    rest={x for x,v in tx.items() if v and x not in keys}
    var={(i,b) for t,i,b,_ in axes if t==0}
    assert len(keys)==28 and len(rest)==1021 and len(var)==4
    rows=[]
    for h in sorted(rest):
        assert all(j<177 for j in tx[h])
        r=split(audit['branch'](tx[h],z))
        assert not extras(cells(r))
        if h not in var:rows.append(r)
    print('fixed exterior',len(rows),'rank',audit['rank'](rows))
    assert audit['rank'](rows)==176
    support={key:[set() for _ in A] for key in special}
    for a,d in product(I,repeat=2):
        paths,last=audit['realize'](axes,tx,z,a,d)
        for (kind,i),ids in special.items():
            for ab in ids:
                r=split(audit['branch'](paths[ab],last))
                w=cells(r)
                assert all(w)
                for c in A:support[kind,i][c].update(w[c])
                if kind in 'MQ':
                    assert extras(w)=={edge(i,j) for j in I if j!=i and a in (i,j)},(kind,i,a,d,w)
                if kind=='N':assert any(v[:3]==(0,0,0) for v in extras(w))
                if kind=='R':assert little(i) in w[0]
    for (kind,i),w in support.items():
        others={k for k,t in support.items() if k!=(kind,i) and common(t,w)}
        if kind!='Q':
            assert any(all(len(set(v))<4 for v in cell) for cell in w)
        if kind=='M':
            assert others<={('Q',j) for j in I if i!=j}
        if kind=='P':assert not others
        if kind=='N':assert others<={('R',i),('Q',i)}
        if kind=='R':
            assert others<={('N',i),('Q',i)}
            assert all(v[:3]!=(0,0,0) for v in extras(w))
            assert little(i) not in support['Q',i][0]
        if kind in 'MQ':
            assert extras(w)=={edge(i,j) for j in I if i!=j}
    for size in range(1,5):
        for p in combinations(I,size):
            deg={i:sum(bool({i,j}&set(p)) for j in I if i!=j) for i in I}
            assert min(deg.values())==(1 if size==1 else 2 if size==2 else 3)
    print('PASS 28 exceptional branches, 16 vertex checks, all 15 supports')
    print('PASS residual compatibility for M,N,P,Q,R, triple and pair witnesses')
if __name__=='__main__':check()
