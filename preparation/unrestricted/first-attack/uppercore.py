"""Exact construction from separated191, with optional simultaneous q changes."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name('core.py'))).items()if not k.startswith('_')})
storage=SRC/'static-review'/'first'
case=load(storage/'separated191.json')
axes=load(storage/'separated191-axes.json')
assert case['layers'][0]==doc['layers'][0] and len(case['layers'][2])==191
tx={}
for s,(d,e) in enumerate(zip(doc['layers'][1],case['layers'][1],strict=True)):
    assert all(d[k]==e[k]for k in ('skip','read'))
    for b in (-1,*A):
        r=e['next_skip']if b<0 else e['next_read'][b]
        if r:tx[s,b]={int(k):D(x)*56 for k,x in r.items()}
        assert sum(tx.get((s,b),{}).values())==56*sum(D(z)for z in (e['skip']if b<0 else e['read'][b]).values())
coeff=defaultdict(Counter)
for t,s,c,j,*d in axes:
    assert t==1 and len(d)==8 and (c,j)not in coeff[s]
    row=tuple(map(D,d))
    assert sum(row[:4])==sum(row[4:])==0
    coeff[s][c,j]=row
def split(s,p=0,q=0):
    row=case['layers'][2][s]
    r=Counter()
    for c in (-1,*A):
        text=row['skip']if c<0 else row['read'][c]
        for j,t in text.items():
            w=list(Y[int(j)])
            if c>=0:w.remove(c)
            z=D(t)
            v=coeff.get(s,{}).get((c,int(j)))
            if v:z+=(v[p-1]if p else 0)+(v[q+3]if q else 0)
            assert z>=0
            if z:r[c,tuple(w)]=z
    for v in set(y for c,y in r if c>=0):
        m=min(r[c,v] for c in A)
        if m:
            r[-2,v]=m
            for c in A:r[c,v]-=m
    return +r
def combine(*terms):
    z=Counter()
    for w,r in terms:
        for i,k in r.items():z[i]+=w*k
    return Counter({j:x for j,x in z.items()if x})
def mass(r):
    assert min(r.values(),default=1)>0
    t={sum(x for (c,v),x in r.items()if c<0 or c==d)for d in A}
    assert len(t)==1
    return t.pop()
def normalized(r):return combine((1/mass(r),r))
L=[split(s)for s in range(191)]
assert all(mass(r)==1 for r in L)
def fkey(r):return tuple(sorted(r.items()))
def sig(s):
    return frozenset((w,m)for w,d,_ in prefix for k,m in d if k==s)
sig2id={sig(s):s for s in range(179)}
assert len(sig2id)==179
def perm(v,p):return canon(p[t]for t in v)
def px(i,p):return p[i]if i>=0 else i
def sx(row,p):return Counter({(px(c,p),perm(v,p)):x for (c,v),x in row.items()})
def mapstate(p):
    z={s:sig2id[frozenset(((*perm(w[:-1],p),p[w[-1]]),n)for w,n in raw)] for raw,s in sig2id.items()}
    for i in I:assert z[K[i]]==K[p[i]]and z[K[i]+1]==K[p[i]]+1
    assert {(z[s],px(b,p)):sum(row.values())for (s,b),row in tx.items()}=={ab:sum(row.values())for ab,row in tx.items()}
    return z
grp=[(0,*t)for t in permutations(I)]
st={p:mapstate(p)for p in grp}
def shift(ab,p):return st[p][ab[0]],px(ab[1],p)
