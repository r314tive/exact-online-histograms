"""Audit the absolute profile at the center, the nine pasts and all five tables.
Run with python3 -IB. Only JSON and Python's standard library are used.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from math import comb
from pathlib import Path
import json

if not __debug__:
    raise SystemExit('Enable assertions')
root = Path(__file__).resolve().parents[1]
A = tuple(range(5))
freq = Counter(tuple(sorted(x)) for x in product(A, repeat=5))
Y = sorted(freq)
ind = {y:k for k,y in enumerate(Y)}
def common(read):
    old = []
    for c,r in enumerate(read):
        o = Counter()
        for k,m in r.items():
            w = list(Y[k])
            w.remove(c)
            o[tuple(w)] += m
        old.append(o)
    x = old[0]
    for o in old[1:]:
        x = x & o
    return sum(x.values())

@lru_cache(None)
def target(z):
    allc = [Counter(ind[tuple(sorted(t))] for t in combinations(z+(c,),5)) for c in A]
    s = allc[0]
    for r in allc[1:]:
        s = s & r
    rows = [r-s for r in allc]
    d = comb(len(z)+1,5)
    tab = {(c,k):F(m,d) for c,r in enumerate(rows+[s]) for k,m in r.items()}
    return tab, F(common(rows), d)

def decode(r,n):
    def parse(x,limit):
        d = {int(k):F(v) for k,v in x.items()}
        assert len(d)==len(x) and all(0<=k<limit and m>0 for k,m in d.items())
        return d
    def entries(pre,limit):
        q = [parse(x,limit) for x in r[pre+'read']]+[parse(r[pre+'skip'],limit)]
        assert len(q)==6 and all(sum(x.values())+sum(q[5].values())==1 for x in q[:5])
        return q
    a = entries('',126)
    t = entries('next_',n) if n else []
    if n: assert sum(a[5].values())==sum(t[5].values())
    return {(c,k):m for c,r in enumerate(a) for k,m in r.items()}, common(a[:5]), t

def step(L,mix,c):
    out = Counter()
    for i,m in mix.items():
        for u in (5,c):
            for j,p in L[i][2][u].items():
                out[j] += m*p
    assert sum(out.values())==1
    return out

def deficit(L,mix,w):
    wanted, best = target(tuple(sorted(w)))
    actual = Counter()
    for i,m in mix.items():
        for k,p in L[i][0].items():
            actual[k] += m*p
    assert dict(actual)==wanted
    return 336*(best-sum(m*L[i][1] for i,m in mix.items()))

def center(w,b):
    if len(set(w))==5:
        j = next(i for i in A if w.count(i)==2)
        if j==0: return F(68,3) if b==0 else 4
        if b!=j: return 0
        return F(32 if len(set(w[:5]))==5 or 0 not in w[:5] else 16,3)
    if len(set(w))==4 and w.count(0) in (2,3):
        return F(w.count(0),3)*(F(37,4) if b==0 else F(9,2) if b not in w else 5)
    return 0

def read(path):
    def unique(pairs):
        q = dict(pairs)
        assert len(q)==len(pairs)
        return q
    doc=json.loads((root/path).read_bytes(),object_pairs_hook=unique)
    assert doc['k']==5
    return doc['layers']
orig = read('exact/data/machine179.json')
for name,n,mean,improved in [('D',176,F(54,15625),0),('better179',176,F(358,109375),3600),
                             ('swap179',179,F(554,171875),5400),('horizon',1037,F(48,15625),33600),
                             ('mean209',209,F(48,15625),33600)]:
    doc = orig if name=='D' else read('constrained/'+name+'.json')
    assert list(map(len,doc))==[126,179,n] and orig[0]==doc[0]
    assert all(r[k]==s[k] for r,s in zip(orig[1],doc[1]) for k in ('read','skip'))
    if name=='better179': assert doc[2]==orig[2]
    first,mid,last = [[decode(r,z) for r in L] for L,z in zip(doc,(179,n,0))]
    if n==209:
        sk = [sum(m for (c,k),m in r.items() if c==5) for r,_,_ in last]
        assert sk.count(1)==27
        assert sum(0<s<1 and s+p==1 for s,(_,p,_) in zip(sk,last))==99
        assert sum(p==1 for _,p,_ in last)==39
        assert sum(s==p==0 for s,(_,p,_) in zip(sk,last))==44
    groups, reached, loss, mult = {}, {}, {}, Counter()
    for h,x in enumerate(Y):
        assert deficit(first,{h:1},x)==0
        for a in A:
            w = x+(a,)
            mu = reached[w] = step(first,{h:1},a)
            assert deficit(mid,mu,w)==0
            for b in A:
                z=tuple(sorted(w+(b,)))
                key=b,z,tuple(sorted(mu.items()))
                if key not in groups:
                    groups[key]=deficit(last,step(mid,mu,b),z)
                loss[w,b]=groups[key]
                mult[w,b]=5*freq[x]
                if n in (209,1037): assert loss[w,b]==center(w,b), (w,b,loss[w,b],center(w,b))
    if name=='D':
        base=loss
        assert set.intersection(*(set(reached[A+(r,)]) for r in A))=={75}
        assert all(reached[A+(r,)][75]==F(1,3) for r in A)
        main=reached[A+(0,)]
        assert len(main)==9
        for i,(l,r) in enumerate([(44,46),(33,35),(26,28),(20,22)],1):
            w=(0,0)+tuple(j for j in A if j!=i)
            assert main[l]==F(41,336) and main[r]==F(15,336) and min(reached[w][l],reached[w][r])>0
        for s,b in ((119,1),(129,2),(132,3),(141,4)):
            actual={w:m[s] for w,m in reached.items() if m[s]}
            assert actual=={tuple(sorted(k for k in A+(b,) if k!=i))+(i,):F(1,2)
                            for i in A if i not in (0,b)}
        assert 336*sum(target(tuple(sorted(w+(b,))))[1]*(mult[w,b]//5)
                       for w,b in mult)==15524250
    assert len(groups)==1070 and sum(mult.values())==5**8
    assert all(0<=loss[k]<=base[k] for k in loss)
    assert sum(mult[k] for k in loss if loss[k]<base[k])==improved
    assert max(loss.values())==F(68,3) and sum(mult[k]*v for k,v in loss.items())==336*5**8*mean
    print(name, n, 'peak',max(loss.values())/336,'mean',mean,'improved',improved,'PASS',flush=True)
