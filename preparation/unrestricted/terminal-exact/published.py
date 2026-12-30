"""Replay both published validators and compare their results with the integer checker."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from itertools import combinations,product
from collections import Counter
import runpy,sys
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
sec=runpy.run_path(str(here.parents[1]/'constrained'/'section.py'))
wit=runpy.run_path(str(here/'witness.py'))
engine=wit['engine']
I,A,Y=wit['I'],wit['A'],wit['Y']
unit,bar=wit['unit'],wit['bar']

def pure(law):
    # A pure row has no 01234 skip and no free read after the maximal common part.
    c=law['skip']
    if str(Y.index(A)) in c:return False
    r=law['read']
    return all(len({Q(rr.get(str(engine['put'][c,v]),0))for c,rr in enumerate(r)})==1 for v in engine['V'])
def rank(rows):
    basis={}
    for row in rows:
        t=list(row)
        for i in range(len(t)):
            if not t[i]:continue
            if i not in basis:
                basis[i]=[x/t[i] for x in t];break
            t=[a-t[i]*b for a,b in zip(t,basis[i])]
    return len(basis)
def output_axes(rows,dim):
    # Take the conditional output law for every input, combining skip with read.
    values={}
    for (l,i,c,j),z in rows.items():
        if not l:continue
        for b in (A if c<0 else (c,)):
            k=i,b,j
            v=values.setdefault(k,[Q(0)]*4)
            for m in range(4):v[m]+=z[m+4*dim]
    return {i:rank([z for k,z in values.items() if k[0]==i]) for i in {k[0]for k in values} if any(any(z)for k,z in values.items()if k[0]==i)}
def analyze(table,axes,n):
    P=output_axes(axes,0)
    R=output_axes(axes,1)
    assert len(R)==8 and set(R.values())=={3}
    assert len(P)==(n-166 if n>185 else 0)
    assert len(P.keys()|R.keys())==(n-166 if n>185 else 8)
    print('PASS conditional rank histograms',n,'p',sorted(Counter(P.values()).items()),'q',sorted(Counter(R.values()).items()))
def confirm(doc,p,q,n):
    raw=wit['save'](doc)
    assert raw==sec['normalize'](doc)
    sec['verify'](raw,p,q,n)
    npure=sum(map(pure,doc['layers'][2]))
    assert npure==(156 if n==187 else 155)
    return sha256(raw).digest()

def audit(full=True):
    store=wit['Witness']()
    ids=set()
    calls=0
    for name in engine['families']:
        base,rows=store.table(name)
        n=int(name[-3:])
        fixed={'staticStar185':unit(2),'staticPath185':engine['path']}.get(name)
        analyze(base,rows,n)
        corners=[*(product([fixed] if fixed else map(unit,I),map(unit,I))),(fixed or bar,bar)]
        group=[]
        for p,q in corners:
            doc=sec['lift'](base,rows,p,q)
            assert doc==wit['interpolate'](base,rows,p,q)
            assert doc['layers'][0]==store.base['layers'][0]
            key=confirm(doc,p,q,n)
            assert key not in ids
            ids.add(key);calls+=1
            group.append(doc)
        sec['common'](group,{i for t,i,c,j in rows if t})
        print('PASS corners plus center',name,len(group),'pure',156 if n==187 else 155)
    assert calls==44
    if full:
        special=[unit(i)for i in I]+[tuple(Q(j in e,2)for j in I)for e in combinations(I,2)]
        general=[bar,tuple(Q(i,10)for i in I),(Q(0),Q(1,4),Q(3,4),Q(0))]
        for p in special+general:
            group=[]
            for q in [bar,*map(unit,I)]:
                doc,n=store.make(p,q)
                assert n==(185 if p in special else 186) and doc['layers'][0]==store.base['layers'][0]
                ids.add(confirm(doc,p,q,n));calls+=1
                group.append(doc)
            assert all(d['layers'][1]==group[0]['layers'][1] for d in group)
            sec['common'](group,{i for i in range(n)if any(d['layers'][2][i]!=group[0]['layers'][2][i]for d in group[1:])})
            print('PASS entire q with same middle rows',tuple(map(str,p)),n)
        assert calls==109
    print('PASS published checks',calls,'distinct tables',len(ids))
if __name__=='__main__':audit('--corners'not in sys.argv)
