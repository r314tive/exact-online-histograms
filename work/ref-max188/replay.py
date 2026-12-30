"""Independent exact affine audit of stop, decoder, cost and seminorms.
All polynomials represented in the basis (1,p1,p2,p3,q1,q2,q3).
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations_with_replacement, combinations, product
from math import comb, factorial, prod
from collections import defaultdict, Counter
from functools import lru_cache
import gzip, json, os, sys, platform, hashlib, time

assert __debug__ and sys.flags.isolated and os.nice(0)>=15
U=Path(__file__).resolve().parents[1]
A='01234'
I=A[1:]
Y=[''.join(a) for a in combinations_with_replacement(A,5)]
Z=(0,)*7
def c(a): return (a,0,0,0,0,0,0)
def add(a,b): return tuple(x+y for x,y in zip(a,b,strict=True))
def diff(a,b): return tuple(x-y for x,y in zip(a,b,strict=True))
def scale(n,a): return tuple(n*x for x in a)
def bary(x):
    return min(x[0],x[0]+min(x[1:4])) + min(0,*x[4:])
def dot(a,p,q): return a[0]+(a[p] if p!=4 else 0)+(a[3+q] if q!=4 else 0)
def total(row): return tuple(map(sum,zip(*row.values()))) if row else Z
def merged(left,right):
    ans=left.copy()
    for k,v in right.items(): ans[k]=add(ans.get(k,Z),v)
    return {k:v for k,v in ans.items() if v!=Z}
def weighted(prob,rows):
    out={}
    for l,a in prob.items():
        for k,b in rows[l].items(): out[k]=add(out.get(k,Z),scale(a,b))
    return {k:v for k,v in out.items() if v!=Z}
def unique(ls):
    assert len(dict(ls))==len(ls)
    return dict(ls)
def load(path):
    raw=path.read_bytes()
    print(path.name,len(raw),hashlib.sha256(raw).hexdigest())
    return json.loads(gzip.decompress(raw) if path.suffix=='.gz' else raw,object_pairs_hook=unique)
def histogram_index(x,bound):
    k=int(x)
    assert 0<=k<bound and str(k)==x
    return k
def affine_document(path):
    f,axis=load(path)
    ref=load(U.parent/'exact/data/machine179.json')
    assert set(f)=={'k','layers'} and f['k']==5
    assert list(map(len,f['layers']))==[126,179,188]
    assert f['layers'][0]==ref['layers'][0]
    print('first layer identical. Changes to stage seven skip or decoder vs machine179',
          sum((a['skip'],a['read'])!=(b['skip'],b['read']) for a,b in zip(f['layers'][1],ref['layers'][1],strict=True)))
    a={}
    for line in axis:
        kind,l,j,y,*co=line
        assert kind==1 and 0<=l<188 and -1<=j<5 and 0<=y<126 and (l,j,y) not in a
        co=list(map(Q,co))
        assert len(co)==8 and sum(co[:4])==sum(co[4:])==0
        a[l,j,y]=(co[3]+co[7], *(x-co[3] for x in co[:3]),*(x-co[7] for x in co[4:7]))
    layers=[]
    for step,layer in enumerate(f['layers']):
        vals=[]
        for l,raw in enumerate(layer):
            assert set(raw)==({'skip','read'} if step==2 else {'skip','read','next_skip','next_read'})
            assert len(raw['read'])==5
            out=[]
            for j,row in enumerate([raw['skip']]+raw['read'],-1):
                ans={}
                for y,x in row.items():
                    k=histogram_index(y,len(Y))
                    val=add(c(Q(x)),a.pop((l,j,k),Z) if step==2 else Z)
                    assert bary(val)>=0 and val!=Z
                    if j!=-1: assert str(j) in Y[k]
                    ans[Y[k]]=val
                out.append(ans)
            for x in out[1:]: assert add(total(out[0]),total(x))==c(1)
            if step<2:
                assert len(raw['next_read'])==5
                dest=[]
                for j,row in enumerate([raw['next_skip']]+raw['next_read']):
                    nxt={histogram_index(y,len(f['layers'][step+1])):Q(x) for y,x in row.items()}
                    assert all(v>0 for v in nxt.values()) and c(sum(nxt.values()))==total(out[j])
                    dest.append(nxt)
            else: dest=None
            vals.append((out,dest))
        layers.append(vals)
    assert a=={},a # A nonnegative affine coordinate with zero centre must be identically zero.
    return layers
def prepare(out):
    old=[{y.replace(str(i),'',1):x for y,x in row.items()} for i,row in enumerate(out[1:])]
    # Maximum prep per old part requires a common minimizing input on the entire product.
    ans={}
    for v in set().union(*old):
        seq=[r.get(v,Z) for r in old]
        lo=next(x for x in seq if all(bary(diff(y,x))>=0 for y in seq))
        assert bary(lo)>=0
        if lo!=Z: ans[v]=lo
    # S_y must be the full common mass at every reachable label.
    for y in set().union(*out):
        assert any(y not in row for row in out[1:])
    return ans
@lru_cache(None)
def law(past):
    # Derive forced joint laws by direct counting of distinguishable subsets.
    hist=[]
    for i in A:
        raw=Counter(''.join(sorted(x)) for x in combinations(past+i,5))
        hist.append({y:Q(z,comb(len(past)+1,5)) for y,z in raw.items()})
    skip={y:min(h[y] for h in hist) for y in set.intersection(*(set(h) for h in hist))}
    read=[]
    for h in hist:
        read.append({y:c(x-skip.get(y,0)) for y,x in h.items() if x>skip.get(y,0)})
    out=[{y:c(x) for y,x in skip.items()}]+read
    return out,total(prepare(out))
def deficit(w,b):
    if len(w)!=6:return Z
    if len(set(w))==5:
        d=next(x for x in A if w.count(x)==2)
        if d=='0': return c(Q(68,3) if b=='0' else 4)
        return c(Q(32 if w[-1] in ('0',d) else 16,3) if b==d else 0)
    if len(set(w))==4 and w.count('0') in (2,3):
        i=next(x for x in I if x not in w)
        def weight(p,q):
            return Q(w.count('0'),3)*((8+(q==i) if b=='0' else Q(7,2) if b==i else 4)+4*(p==i))
        w0=weight('4','4')
        return (w0,*(weight(i0,'4')-w0 for i0 in '123'),*(weight('4',i0)-w0 for i0 in '123'))
    return Z
def replay(layers, mass=290):
    histories={y:{l:Q(1)} for l,y in enumerate(Y)}
    allcosts=Z
    peak=0
    for step,layer in enumerate(layers,6):
        assert set().union(*histories.values())==set(range(len(layer)))
        print('stage',step,'past classes',len(histories),'reachable',len(layer),flush=True)
        if step==8:
            hits=[(l,j,r[172]) for l,(_,dest) in enumerate(layers[1]) for j,r in enumerate(dest,-1) if 172 in r]
            assert hits==[(33,0,Q(mass,738))]
        new={}
        allrows=[[out[j] for out,_ in layer] for j in range(6)]
        preps=[total(prepare(out)) for out,_ in layer]
        for word,prob in histories.items():
            assert sum(prob.values())==1 and min(prob.values())>0
            target,best=law(''.join(sorted(word)))
            for j in range(6):
                assert weighted(prob,allrows[j])==target[j],(word,j)
            available=Z
            for l,w in prob.items():available=add(available,scale(w,preps[l]))
            actual=scale(336,diff(best,available))
            assert actual==(deficit(word[:-1],word[-1]) if step==8 else Z),(word,actual)
            if step<8:
                for j,letter in enumerate(A,1):
                    p=defaultdict(Q)
                    for l,w in prob.items():
                        for z in [0,j]:
                            for k,v in layer[l][1][z].items(): p[k]+=w*v
                    new[word+letter]=dict(p)
            else:
                n=factorial(5)//prod(factorial(word[:5].count(x)) for x in A)
                allcosts=add(allcosts,scale(Q(n,336*5**7),actual))
                peak=max(peak,-bary(scale(-Q(1,336),actual)))
        histories=new
    assert allcosts==c(Q(48,15625)) and peak==Q(17,252)
    print('mean',allcosts[0],'peak',peak,'earlier deficits zero')
def seminorms(layer):
    entries={}
    for l,(out,_) in enumerate(layer):
        for j in range(5):
            obs=merged(out[0],out[1+j])
            assert total(obs)==c(1)
            for p,p2,q,q2 in product(range(1,5),repeat=4):
                if p==p2 and q==q2:continue
                tv=sum(abs(dot(a,p,q)-dot(a,p2,q2)) for a in obs.values())*Q(1,2)
                if tv==0:continue
                key='q' if p==p2 else 'p' if q==q2 else 'joint'
                if tv>entries.get((l,key),(0,))[0]:
                    entries[l,key]=(tv,j,p,p2,q,q2)
    for k in ('p','q','joint'):
        part={l:v for (l,d),v in entries.items() if d==k}
        print(k,'count',len(part),'max and first argument (tv,c,p,p2,q,q2)',max(part.values()),flush=True)
        for l in sorted(part):print(l,*map(str,part[l]))
    active={k:{l for l,d in entries if d==k} for k in ('p','q')}
    assert len(active['p'])==14 and len(active['q']|active['p'])==21
    assert active['p']&active['q']=={168}
    assert max(g[0] for (l,d),g in entries.items() if d=='p')==Q(1,7)
    assert max(g[0] for (l,d),g in entries.items() if d!='p')==Q(139,145)
    assert entries[168,'p'][0]+entries[168,'q'][0]==Q(61,270)
    for l,conversion in [(170,1),(172,290)]:
        out=layer[l][0]
        d=merged(out[0],out[1])
        a,b=((2,1),(3,1)) if l==170 else ((1,2),(1,3))
        print('witness',l,'at input 0',a,b)
        deltas=[]
        for y in sorted(d):
            x0,x1=dot(d[y],*a),dot(d[y],*b)
            print(y,x0*conversion,x1*conversion)
            deltas.append(x1-x0)
        assert sum(x for x in deltas if x>0)==(Q(1,7) if l==170 else Q(139,145))
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
    path=U/'ref-upper188/maximum.json.gz'
    print('script',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    layers=affine_document(path)
    replay(layers)
    seminorms(layers[2])
    print('PASS CPU seconds',time.process_time())
