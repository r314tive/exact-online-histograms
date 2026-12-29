"""Independent exact zero-gap witness verifier for m=K=5, D=11 (or D=10).
No dependency on the solver, its indexing, the pricing formula or on floating point.
All star cylinders are summed by successive expansion in each coordinate.
"""
import gzip
import json,math,sys
from itertools import product, permutations, combinations_with_replacement
from fractions import Fraction
from pathlib import Path
from functools import lru_cache

def demand(b,*details):
    if not b:
        raise ValueError(details)

A=tuple(range(5))
S=-1
G=[tuple(w.count(i) for i in A) for w in combinations_with_replacement(A,5)]
answers=set(G)
start={tuple(sorted(g,reverse=True)) for g in G}
def extend(c,a):
    return c[:a]+(c[a]+1,)+c[a+1:]

def verify(path,c,d):
    doc=json.loads(gzip.decompress(path.read_bytes()))
    demand(doc['c']==list(c) and doc['d']==d,'wrong instance',path)
    demand(type(doc['unit']) is int and doc['unit']>0,'unit')
    raw=[(tuple(h),tuple(g),Fraction(t)) for h,g,t in doc['entries']]
    mult=math.lcm(*(x.denominator for _,_,x in raw))
    unit=doc['unit']*mult
    group=[p for p in permutations(A) if tuple(c[i] for i in p)==c]
    # The group acts by renaming letters. The five histogram digits are
    # permuted in the opposite direction from the transcript symbols.
    act=[(p+(S,),{g:tuple(g[p.index(i)] for i in A) for g in G}) for p in group]
    layers=[{} for _ in range(d+1)]
    for h,g,v in raw:
        demand(g in answers and all(type(i) is int for i in h+g)
               and 0<len(h)<=d and S in h and set(h)<=set(A+(S,)) and v>0,'bad certificate entry',h,g)
        value=v*mult
        demand(value.denominator==1)
        for p,index in act:
            t=tuple(p[a] for a in h)
            out=layers[len(t)].setdefault(t,{})
            demand(out.setdefault(index[g],value.numerator)==value.numerator,'inconsistent orbit')
    del doc,raw
    @lru_cache(None)
    def target(n):
        z,r=divmod(unit,math.comb(sum(n),5))
        demand(not r)
        W={g:z*math.prod(math.comb(x,y) for x,y in zip(n,g)) for g in G if all(x>=y for x,y in zip(n,g))}
        demand(sum(W.values())==unit,'law')
        return W
    @lru_cache(None)
    def common(n):
        laws=[target(extend(n,a)) for a in A]
        return {g:min(x.get(g,0) for x in laws) for g in laws[0] if all(g in x for x in laws)}
    @lru_cache(None)
    def counts(w):
        return c if not w else extend(counts(w[:-1]),w[-1])

    f={():unit}
    checks=branches=0
    for j in range(1,d+1):
        layer=layers[j]
        for h in product(A+(S,),repeat=j):
            if S in h:f[h]=sum(layer.get(h,{}).values())
        # A partial transcript contributes to every full word in its cylinder.
        # Leave the last coordinate untouched to check skip and read separately.
        for i in range(j-1):
            next_layer={}
            for h,out in layer.items():
                for a in (A if h[i]==S else (h[i],)):
                    dest=next_layer.setdefault(h[:i]+(a,)+h[i+1:],{})
                    for g,v in out.items():dest[g]=dest.get(g,0)+v
            layer=next_layer
        for w in product(A,repeat=j-1):
            skip=layer.get(w+(S,),{})
            demand(skip==common(counts(w)),'nonoptimal skip law',w)
            for a in A:
                u=w+(a,)
                law=target(counts(u))
                part=layer.get(u,{})
                demand(all(v+skip.get(g,0)<=law.get(g,0) for g,v in part.items()),
                       'negative residual for full transcript',u)
                f[u]=unit-sum(skip.values())-sum(part.values())
                demand(f[u]>=0)
                checks+=1
        for h in product(A+(S,),repeat=j-1):
            for a in A:
                demand(f[h]==f[h+(S,)]+f[h+(a,)],'flow',h,a)
                branches+=1
        layers[j]=None
    print(''.join(map(str,c)),d+5,checks,len(f),branches,'0',sep='\t',flush=True)
    return checks,len(f),branches

if __name__=='__main__':
    root=Path(__file__).resolve().parents[1]
    d=(int(sys.argv[1]) if len(sys.argv)>1 else 11)-5
    demand(d in (5,6))
    print("counts\tD\tfixed_suffixes\ttranscripts\tflow_identities\texcess")
    totals=[0]*3
    for c in sorted(start,reverse=True):
        name='zero-%s-%s.json.gz'%(d+5,''.join(map(str,c)))
        files=[f for f in (root/'five'/name,root/'fixed'/name,root/'witness'/name) if f.is_file()]
        demand(len(files)==1,'certificate not unique or missing',name)
        totals=[x+y for x,y in zip(totals,verify(files[0],c,d))]
    demand(len(start)==7)
    print('PASS',len(start),'cases, totals',*totals)
