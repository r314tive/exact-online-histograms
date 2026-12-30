"""Independent JSON-only verifier. No LP, imports from project code or tolerances."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
A=tuple(range(5))
I=A[1:]
Y=tuple(combinations_with_replacement(A,5))
Yid={v:i for i,v in enumerate(Y)}
X=tuple(combinations_with_replacement(A,4))
U=tuple(v for v in X if len(set(v))==4)
extend={v:tuple((c,Yid[tuple(sorted(v+(c,)))]) for c in A) for v in X}
ALL=(-1,Yid[A])

def distinct(pairs):
    v=dict(pairs)
    assert len(v)==len(pairs)
    return v

def read(p):
    data=p.read_bytes()
    print(sha256(data).hexdigest(),p.name)
    return json.loads(data,object_pairs_hook=distinct)

def parse(row,prefix='',width=126):
    assert len(row[prefix+'read'])==5
    m={}
    for c,v in enumerate([row[prefix+'skip'],*row[prefix+'read']],-1):
        for k,r in v.items():
            i=int(k)
            assert str(i)==k and 0<=i<width and type(r) is str and Q(r)>0
            assert prefix or c==-1 or c in Y[i]
            m[c,i]=Q(r)
    return m

def prepare(m):
    return {v:q for v,cells in extend.items() if cells[0] in m and
            (q:=min(m.get(k,0) for k in cells))}

def column(m,c):
    return {i:x for (a,i),x in m.items() if a==c}

def split(layer,width):
    res=[];moves={}
    for i,r in enumerate(layer):
        assert set(r)=={'skip','read','next_skip','next_read'}
        m=parse(r)
        res.append(m)
        tr=parse(r,'next_',width)
        for a in (-1,)+A:
            moves[i,a]=column(tr,a)
            assert sum(moves[i,a].values())==sum(column(m,a).values())
    return res,moves

def evolve(mu,moves,b):
    a=Counter()
    for i,q in mu.items():
        for key in [(i,b),(i,-1)]:
            for j,x in moves[key].items():a[j]+=q*x
    assert min(a.values())>0 and sum(a.values())==1
    return dict(a)

@cache
def oracle(w):
    # Enumerate samples of positions for each incoming letter, then maximize skip
    # jointly by the pointwise minimum across all possible incoming letters.
    rows=[Counter(Yid[tuple(sorted(t))] for t in combinations((*w,c),5)) for c in A]
    n=sum(rows[0].values())
    skips=rows[0].copy()
    for row in rows[1:]:skips &= row
    out={(-1,t):Q(x,n) for t,x in skips.items()}
    for c,row in enumerate(rows):
        out.update({(c,t):Q(x,n) for t,x in (row-skips).items()})
    return out,sum(prepare(out).values())

def loss336(w,b,point):
    if b is None:return 0
    if len(set(w))==5:
        j=next(i for i in A if w.count(i)==2)
        if j==0:return Q(68,3) if b==0 else 4
        if b!=j:return 0
        return Q(32 if w[-1] in (0,j) else 16,3)
    if len(set(w))==4 and w.count(0)>=2:
        i=next(i for i in I if i not in w)
        p,q=(Q(1,4),)*2 if point is None else tuple(int(i==t) for t in point)
        return Q(w.count(0),3)*((8+q if b==0 else Q(7,2) if b==i else 4)+4*p)
    return 0

def check(rows,cases,point=None):
    scale=lcm(*(x.denominator for m in rows for x in m.values()))
    ready=[];cells=[]
    for m in rows:
        masses=Counter()
        for (c,t),x in m.items():
            assert 0<=t<len(Y) and (c==-1 or c in Y[t]) and x>0
            masses[c]+=x
        assert all(masses[-1]+masses[c]==1 for c in A)
        cells.append([(k,int(x*scale)) for k,x in m.items()])
        ready.append(int(scale*sum(prepare(m).values())))
    visited=set();peak=0;total=Q();count=0
    for w,b,dist,n in cases:
        weights=lcm(*(m.denominator for m in dist.values()))
        got={};p=0
        for i,v in dist.items():
            visited.add(i)
            f=int(v*weights)
            p+=ready[i]*f
            for key,x in cells[i]:got[key]=got.get(key,0)+f*x
        target,best=oracle(tuple(sorted(w if b is None else (*w,b))))
        d=scale*weights
        assert got.keys()==target.keys()
        assert all(got[k]*v.denominator==d*v.numerator for k,v in target.items()),(w,b,point)
        loss=best-Q(p,d)
        assert 336*loss==loss336(w,b,point),(w,b,point,336*loss)
        peak=max(peak,loss)
        total+=loss*n
        count+=n
    assert visited==set(range(len(rows)))
    if len(rows)==194:
        assert count==5**7 and peak==Q(17,252) and total/count==Q(48,15625)
    else:assert peak==total==0

def classify(rows):
    out=[]
    for m in rows:
        p=prepare(m)
        f=Counter({k:v for k,v in m.items() if k[0]>=0})
        for v,x in p.items():
            for k in extend[v]:f[k]-=x
        assert min(f.values(),default=0)>=0
        f=+f
        if not f:
            out.append('all-skip-word' if ALL in m else 'pure')
        elif any(k in f for v,cs in extend.items() if v not in U for k in cs):out.append('exceptional')
        elif any(k in f for v in U for k in extend[v] if k[0] not in v):out.append('diagonal')
        else:out.append('off')
    stats=Counter(out)
    assert stats=={'pure':160,'all-skip-word':1,'exceptional':20,'diagonal':4,'off':9},stats
    return out

def main():
    d=read(here.parents[1]/'exact'/'data'/'machine179.json')
    doc=read(here/'affine194.json')
    assert d['k']==doc['k']==5 and [len(x) for x in doc['layers']]==[126,179,194]
    first,mid,last=doc['layers']
    assert first==d['layers'][0]
    assert all(r[k]==s[k] for r,s in zip(mid,d['layers'][1],strict=True) for k in ('skip','read'))
    first,early=split(first,179)
    mid,base_tx=split(mid,194)
    assert all(set(r)=={'skip','read'} for r in last)
    base_rows=[parse(m) for m in last]
    hist=Counter(tuple(sorted(v)) for v in product(A,repeat=5))
    initial=[(w,None,{i:Q(1)},hist[w]) for i,w in enumerate(Y)]
    past=[(w+(a,),None,evolve(mu,early,a),n) for w,_,mu,n in initial for a in A]
    check(first,initial)
    check(mid,past)
    raw=read(here/'affine194-axes.json')
    axes={}
    for tag,i,c,t,*q in raw:
        assert all(type(u) is int for u in (tag,i,c,t)) and tag in (0,1)
        assert all(type(x) is str for x in q)
        assert (tag,i,c,t) not in axes and len(q)==8
        u,v=tuple(map(Q,q[:4])),tuple(map(Q,q[4:]))
        assert sum(u)==sum(v)==0 and (any(u) or any(v))
        if tag==1:assert 174<=i<=193 and c in A and 0<=t<126
        else:assert i in (21,27,34,45) and c==-1 and 126<=t<=131
        axes[tag,i,c,t]=(u,v)
    assert len(axes)==396
    variable={i for tag,i,c,t in axes if tag}
    assert variable==set(range(174,194))
    assert not variable&{t for tag,i,c,t in axes if not tag}
    minima={(i,v):set(A) for i in variable for v in X}
    for point in (None,*product(I,repeat=2)):
        rows=[r.copy() for r in base_rows]
        tx={key:r.copy() for key,r in base_tx.items()}
        for (tag,i,c,t),(u,v) in axes.items():
            if point is None:continue
            r,k=(rows[i],(c,t)) if tag else (tx[i,c],t)
            r[k]+=u[point[0]-1]+v[point[1]-1]
            assert r[k]>=0
            if not r[k]:del r[k]
        for key,m in tx.items():assert sum(m.values())==sum(base_tx[key].values())
        for (i,v),ss in minima.items():
            g=[rows[i].get(k,0) for k in extend[v]]
            ss.intersection_update(j for j in A if g[j]==min(g))
            assert ss
        kinds=classify(rows)
        active={ab for ab,m in tx.items() if m}
        pure={ab for ab in active if all(kinds[t]=='pure' for t in tx[ab])}
        assert (len(active),len(pure))==(1049,926)
        assert len({t for ab in pure for t in tx[ab]})==160
        cases=[(w,b,evolve(mu,tx,b),n) for w,_,mu,n in past for b in A]
        assert len(cases)==3150
        check(rows,cases,point)
        print('PASS',point,'peak 17/252, mean 48/15625, 160 + 34 labels',flush=True)
    print('PASS all stops, D prefix and middle stopping rules, all profiles, 1400 common minimizers')

if __name__=='__main__':main()
