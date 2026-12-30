"""Reconstruct all 170 constant labels, and check the short p-fixed option."""
from pathlib import Path
import runpy,os,sys,platform
from itertools import combinations,combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
if not __debug__:raise SystemExit('enable assertions')
home=Path(__file__).resolve().parent
ns=runpy.run_path(str(home/'uniform.py'))
for name in 'A I Y U L normalized k unit bar decode output tv'.split():globals()[name]=ns[name]
def w(*v):return tuple(sorted(v))
pairs=[(2,3),(1,4),(4,1),(3,2)]
def ordinary():
    labels=[]
    def add(d):
        d=normalized(Counter({k:Q(x)for k,x in d.items()if x}))
        assert d==L[len(labels)],(len(labels),d,L[len(labels)])
        labels.append(d)
    merged=[];solo=[];joint=[]
    for i,(p,h)in enumerate(pairs,1):
        r,=set(I)-{i,p,h}
        merged.append((w(i,i,h,r),w(0,i,i,r)))
        solo.append(w(i,*U[p]))
        joint.append({(-1,w(i,*U[j])):1 for j in (0,h)})
    special=set().union(*merged)
    assert len(special)==8
    for v in Y:
        row=Counter({(-1,v):1})
        for j in A:
            v0=v[:j]+v[j+1:]
            if len(set(v0))<3 or (v0 in special and v not in solo):row[-2,v0]+=Q(1,3)
        add(row)
    for v in combinations_with_replacement(A,4):
        if len(set(v))>=3 and v not in special:add({(-2,v):1})
    for a,b in merged:add({(-2,a):1,(-2,b):1})
    assert len(labels)==157
    def W(i,c,j):
        if c!=i:return Q(int(j==i))
        return Q(int(j>0 and i!=j),4-int(i!=0))
    for i in A:add({(c,U[j]):W(i,c,j)for c in A for j in A})
    for i in I:add(joint[i-1]|{(c,U[j]):Q(2,9)*(int(c!=j)-W(i,c,j))for c in A for j in A})
    for i in I:add(joint[i-1]|{(c,U[j]):Q(4,9)*(int(c==j)if c!=i else W(i,c,j))for c in A for j in A})
    assert len(labels)==170
    print('PASS 126 skip, 27 single, 4 merged, 5 off-diagonal W, 4 mixed and 4 diagonal labels')
def singleton():
    prior=runpy.run_path(str(home.parent/'refute180'/'step186'/'emit.py'))
    for tag in ('staticStar185','staticPath185','one186'):
        doc,axis,_=prior['family'](tag)
        p=prior['short'].get(tag,bar)
        docs=[prior['sec']['lift'](doc,axis,p,unit(i))for i in I]
        assert all(t['layers'][:2]==docs[0]['layers'][:2]for t in docs)
        if '--full' in sys.argv:
            for i,t in enumerate(docs,1):prior['sec']['verify'](prior['sec']['normalize'](t),p,unit(i),int(tag[-3:]))
        values=[[output(decode(d))for d in t['layers'][2]]for t in docs]
        scales=[max(tv(a,b)for a,b in combinations(rows,2))for rows in zip(*values,strict=True)]
        assert sum(bool(s)for s in scales)==8 and max(scales)<=Q(2,3)
        print('PASS',tag,'q coefficients',*[s for s in scales if s],'max',max(scales))
if __name__=='__main__':
    print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    ordinary();singleton()
