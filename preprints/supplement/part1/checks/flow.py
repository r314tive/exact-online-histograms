"""Verify a rational LP witness for the five-position game by exact transcript masses."""
import runpy
from pathlib import Path
from itertools import product
from collections import Counter
import contextlib,io
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Assertions required')
with contextlib.redirect_stdout(io.StringIO()):
    lib=runpy.run_path(str(Path(__file__).with_name('five.py')))
play,law,r=[lib[k] for k in ('play','law','unavoidable')]
def words(alpha,d):
    return map(''.join,product(alpha,repeat=d))
def compatible(w):
    return map(''.join,product(*[(a,'*') for a in w]))
M=30
f={};read={};skip={};out={}
def insert(D,k,n):
    assert D.setdefault(k,n)==n
for w in words('AB',5):
    mass=Counter();reads=Counter();skips=Counter();answers=Counter()
    for t in range(M):
        result,seen=play(w,t)
        h=''
        mass[h]+=1
        for i in range(1,6):
            if i in seen:reads[h]+=1;h+=w[i-1]
            else:skips[h]+=1;h+='*'
            mass[h]+=1
            answers[h,result[i-1]]+=1
    for i in range(6):
        for h in compatible(w[:i]):
            insert(f,h,mass[h])
            if i<5:
                insert(read,h,reads[h])
                insert(skip,h,skips[h])
            if i:
                for g in (['A','B'] if i==1 else ['AA','AB','BB']):
                    insert(out,(h,g),answers[h,g])
assert f['']==M
constraints=0
for h,n in f.items():
    if len(h)<5:
        assert n==read[h]+skip[h]
        assert skip[h]==f[h+'*']
        assert read[h]==f[h+'A']==f[h+'B']
    if h:
        assert n==sum(z for (j,g),z in out.items() if j==h)
    constraints+=1
for d in range(1,6):
    gap=[]
    for w in words('AB',d):
        target=law(w)
        assert sum(f[h] for h in compatible(w))==M
        for g in (['A','B'] if d==1 else ['AA','AB','BB']):
            assert F(sum(out[h,g] for h in compatible(w)),M)==target.get(g,0)
        cost=F(sum(read[h] for j in range(d) for h in compatible(w[:j])),M)
        delta=cost-sum(r(w[:j]) for j in range(d))
        assert delta>=0
        gap.append(delta)
    print('horizon',d,'words',len(gap),'max excess',max(gap))
    assert max(gap)==(F(1,15) if d==5 else 0)
print('PASS transcript nodes',constraints,'positive',sum(n>0 for n in f.values()),'denominator',M)
