"""Independent exact prices for a suffix of length three or four.

The certificate is a collection of rational row multipliers. There is no
LP solver dependency. We check the coefficient of each nonnegative variable
directly by walking the histories, without reading any solver matrix.
"""
import json,sys
from itertools import product
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from math import comb,prod
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from three import bound,hist

A=tuple(range(5))
S=-1
T=(S,*A)
N=72072
Y=range(126)
# Same enumeration as combinations of five positions with replacement,
# here obtained directly by sorting decreasing occupation vectors.
OUT=sorted((x for x in product(range(6),repeat=5) if sum(x)==5),reverse=True)
assert len(OUT)==126
def add(x,w):
    return tuple(n+w.count(j) for j,n in enumerate(x))
def compatible(h):
    return product(*(A if j==S else (j,) for j in h))
def parts(w):
    return product(*((j,S) for j in w))
@lru_cache(None)
def law(p):
    scale,r=divmod(N,comb(sum(p),5))
    assert r==0
    z=tuple(scale*prod(comb(b,a) for b,a in zip(p,y)) for y in OUT)
    assert sum(z)==N
    return z
@lru_cache(None)
def demand(p,a):
    if a==S:
        return tuple(map(min,zip(*(law(add(p,(i,))) for i in A))))
    return tuple(v-q for v,q in zip(law(add(p,(a,))),demand(p,S)))

def decoded(rows):
    tbl={}
    for key,v in rows:
        k=tuple(key)
        assert k not in tbl and type(v) is int and v!=0
        assert type(k[0]) is str and all(type(i) is int for i in k[1:])
        tbl[k]=v
    return tbl

def validate(data):
    x=tuple(data['x'])
    t=tuple(data['t'])
    assert len(x)==5 and len(t) in (2,3) and sum(x)+len(t)==14
    assert all(type(v) is int and v>=0 for v in x)
    assert all(type(v) is int and v in A for v in t)
    scale=data['scale']
    assert type(scale) is int and scale>0
    prices=decoded(data['dual'])
    gt=len(t)
    used=set()
    def val(kind,h,*args):
        k=kind,*h,*args
        if k not in prices:return 0
        used.add(k)
        return prices[k]
    # The charged suffix has a nonnegative vector d moved from skip to
    # every conditional read. The minimization objective is -sum(d).
    total=0
    ncols=0
    for n in range(1,gt+1):
        for w in product(A,repeat=n):
            p=add(x,w)
            for a in T:
                for y,c in enumerate(demand(p,a)):
                    price=val('law',w,a,y)
                    assert price<=0,('sign',w,a,y)
                    total+=price*c
            if n<gt:total+=val('skip',w)*sum(demand(p,S))
    total+=val('skip',())*sum(demand(x,S))
    for y,c in enumerate(demand(add(x,t),S)):
        if c:
            e=val('law',t,S,y)-sum(val('law',t,a,y) for a in A)
            assert e<=-scale,('d',y,e)
            ncols+=1
    def fork(h,a):
        if a!=S:return val('balance',h,a)
        return sum(val('balance',h,i) for i in A)
    for n in range(1,gt+1):
        for h in product(T,repeat=n):
            if S not in h:continue
            # Coefficient of the incoming mass of this incomplete history.
            v,d=h[:-1],h[-1]
            price=-fork(h,S)
            if S in v:price+=fork(v,d)-val('pay',v,d)
            if d==S:price+=sum(val('skip',w) for w in compatible(v))
            assert price<=0,('incoming',h,price)
            ncols+=1
            cover=tuple(compatible(h))
            for a in T:
                # At the exceptional prefix the read component need only
                # lie below the total answer law. Every other upper bound
                # is the ordinary optimal answer component.
                def allowed(w):
                    p=add(x,w)
                    if w==t and a!=S:return law(add(p,(a,)))
                    return demand(p,a)
                supports=map(min,zip(*(allowed(w) for w in cover)))
                base=val('pay',h,a) if n<gt else fork(h,a)
                for y,cap in enumerate(supports):
                    if cap:
                        e=base+sum(val('law',w,a,y) for w in cover)
                        assert e<=0,('answer',h,a,y,e)
                        ncols+=1
    assert used==set(prices),set(prices)-used
    value=Q(-total,N*scale)
    assert 0<value and value==Q(*data['b']),value
    return x,t,value,ncols

def realize(data):
    """Expand a nonnegative history flow and check every stop, no dual used."""
    x,t=tuple(data['x']),tuple(data['t'])
    unit=data['den']
    assert type(unit) is int and unit>0
    weights=decoded(data['primal'])
    assert all(v>=0 for v in weights.values())
    def pull(kind,h,*args):
        return weights.pop((kind,*h,*args),0)
    d=[pull('D',(),y) for y in Y]
    assert Q(sum(d),N*unit)==Q(*data['b']) and sum(d)>0
    V={}
    charged=0
    for n in range(0,len(t)+1):
        for h in product(T,repeat=n):
            if S in h:
                # No residual formula is used at a partly hidden history.
                for a in T:V[h+(a,)]=tuple(pull('Q',h,a,y) for y in Y)
        for w in product(A,repeat=n):
            p=add(x,w)
            hs=[h for h in parts(w) if h!=w]
            for a in T:
                sign=(1 if a!=S else -1) if w==t else 0
                paid=[V[h+(a,)] for h in hs]
                partial=list(map(sum,zip(*paid))) if paid else [0]*126
                V[w+(a,)]=tuple(unit*c+sign*f-b for c,f,b in zip(demand(p,a),d,partial))
                assert min(V[w+(a,)])>=0,('residual',w,a)
        for h in product(T,repeat=n):
            mass=sum(V[h]) if n else N*unit
            if S in h:assert pull('B',h)==mass,('incoming',h)
            for a in A:
                assert sum(V[h+(S,)])+sum(V[h+(a,)])==mass,('balance',h,a)
        # Recompute the stopped law and the local price on each true word.
        for w in product(A,repeat=n):
            saved=tuple(map(sum,zip(*(V[h+(S,)] for h in parts(w)))))
            p=add(x,w)
            assert sum(demand(p,S))*unit-sum(saved)==sum(d)*(w==t)
            for a in A:
                paid=tuple(map(sum,zip(*(V[h+(a,)] for h in parts(w)))))
                assert tuple(c+b for c,b in zip(paid,saved))==tuple(unit*r for r in law(add(p,(a,))))
                charged+=1
    assert not weights
    assert len(V)==sum(6**k for k in range(1,len(t)+2))
    assert charged==sum(5**k for k in range(1,len(t)+2))
    return len(V),charged

def key(x,t):
    # Simultaneous relabelling is equivalent to matching the sorted histogram,
    # counts at all designated letters and the equality pattern in the suffix.
    return tuple(sorted(x)),tuple(x[i] for i in t),tuple(t.index(i) for i in t)
def load(p):
    return json.loads(p.read_bytes())

def reject(name,fn,*args):
    try:fn(*args)
    except AssertionError:print('REJECT',name)
    else:raise ArithmeticError('mutation accepted '+name)

def prove(data):
    goal=Q(7237,50050)
    records={}
    cols=0
    dual=0
    source=None
    for offer in data['prices']:
        x,t,u,n=validate(offer)
        k=key(x,t)
        assert k not in records
        records[k]=u
        cols+=n
        dual+=len(offer['dual'])
        if u==goal and len(t)==3:
            assert source is None
            source=offer.copy()
    # Enumerate labelled choices of b,i,j at sorted histogram x of size 12.
    # x-e_b fixes the histogram of the first eleven letters.
    used=set()
    counts=[0,0,0]
    checked=0
    best=Q(0)
    extremal=set()
    for x in hist(12):
        if tuple(sorted(x))!=x:continue
        for t,n in bound(x).items():
            limit=Q(n,18018)
            kind=0
            k=key(x,t)
            if k in records:
                limit=min(limit,records[k])
                used.add(k)
                kind=1
            for b in A:
                if x[b]==0:continue
                z=tuple(v-(i==b) for i,v in enumerate(x))
                y=(b,*t)
                cur=limit
                kind2=kind
                if cur>goal:
                    k4=key(z,y)
                    assert k4 in records,(x,t,b)
                    used.add(k4)
                    cur=min(cur,records[k4])
                    kind2=2
                assert cur<=goal,(x,t,b,cur)
                if cur==goal:extremal.add(key(z,y))
                best=max(best,cur)
                counts[kind2]+=1
                checked+=1
    assert used==set(records)
    assert best==goal and extremal=={key((0,2,2,2,5),(4,0,1))}
    assert source and tuple(source['x'])==(0,2,2,2,5) and tuple(source['t'])==(4,0,1)
    assert set(data['weight'])=={'den','primal'}
    source.update(data['weight'])
    actual=realize(source)
    assert actual==(1554,780)
    print('PASS',len(records),'dual tables,',dual,'prices,',cols,'nonnegative columns')
    print('PASS sorted base of length 12, all admissible b,i,j',checked,'by stage',counts)
    print('PASS matching four-step policy',len(source['primal']),'positive weights,',*actual)
    print('PASS sharp maximum with eleven known letters',best,'one orbit',sorted(extremal))
    return source

def main():
    data=load(HERE/'four-step.json')
    source=prove(data)
    bad=source.copy()
    bad['b']=[7236,50050]
    reject('stronger bound',validate,bad)
    bad=source.copy()
    bad['dual']=[entry for entry in source['dual'] if entry[0][0]!='law']
    reject('missing answer prices',validate,bad)
    bad=source.copy()
    bad['primal']=[[k,v+int(i==0)] for i,(k,v) in enumerate(source['primal'])]
    reject('unit flow perturbation',realize,bad)
    bad=source.copy()
    bad['primal']=source['primal']+[[['Q',-1,-1,-1,0,126],1]]
    reject('unused fabricated answer',realize,bad)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    main()
