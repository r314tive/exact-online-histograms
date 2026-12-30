"""Independent integer check. Input is restricted to JSON documents."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement as cwr, product
from math import comb, factorial, lcm, prod
from pathlib import Path
import json, os, platform, sys
if not __debug__:
    raise SystemExit('python3 -IBS check.py')
print(platform.platform(), platform.machine(), sys.version.split()[0], 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
root=Path(__file__).resolve().parents[1]
def data(path):
    stream=(root/path).read_bytes()
    print(sha256(stream).hexdigest(),path,flush=True)
    def unique(pairs):
        assert len(pairs)==len(dict(pairs))
        return dict(pairs)
    return json.loads(stream,object_pairs_hook=unique)
A=range(5)
I=range(1,5)
X=list(cwr(A,4))
Y=list(cwr(A,5))
idx={y:k for k,y in enumerate(Y)}
def hist(w):return tuple(sorted(w))
CK=range(-1,5)
grid=list(product(range(1,5),range(5,9)))
Z=(0,)*9
def add(u,v):return tuple(a+b for a,b in zip(u,v,strict=True))
def mul(s,v):return tuple(s*a for a in v)
def floor(u):return u[0]+min(u[1:5])+min(u[5:9])
def corners(u):return tuple(u[0]+u[i]+u[j] for i,j in grid)
def mass(row):
    d={int(key):F(x) for key,x in row.items()}
    assert len(d)==len(row) and all(t>0 for t in d.values())
    return d
def dec(r,p=''):return [mass(r[p+'skip']),*map(mass,r[p+'read'])]
def joint(r,p=''):
    skip,*rd=dec(r,p)
    assert len(rd)==5
    assert all(sum(x.values())+sum(skip.values())==1 for x in rd)
    if not p:assert all(c in Y[y] for c,x in enumerate(rd) for y in x)
    return {(b,y):x for b,part in enumerate([skip,*rd],-1) for y,x in part.items()}
def routes(rows,n):
    tr={}
    for s,r in enumerate(rows):
        law=joint(r)
        nxt=joint(r,'next_')
        for c in CK:
            tr[s,c]={l:t for (a,l),t in nxt.items() if a==c}
            assert all(l in range(n) for l in tr[s,c])
            assert sum(tr[s,c].values())==sum(x for (a,y),x in law.items() if a==c)
    assert set().union(*(set(g) for g in tr.values()))==set(range(n))
    return tr
@lru_cache(None)
def target(w):
    # Enumerate positional subsets independently. Extract skips at minimal reading.
    counts=[Counter(idx[y] for y in choose(hist(w+(c,)),5)) for c in A]
    skip=counts[0].copy()
    for r in counts[1:]: skip &= r
    rows={(-1,y):t for y,t in skip.items()}
    for c,r in enumerate(counts):
        for y,t in (r-skip).items():
            assert c in Y[y]
            rows[c,y]=t
    prep=sum(min(rows.get((c,idx[hist(v+(c,))]),0) for c in A) for v in X)
    return rows,comb(len(w)+1,5),prep
def middle(ys,layer,w):
    out=Counter()
    for s,weight in ys.items():
        for k,r in layer[s].items():out[k]+=weight*r
    wanted,den,_=target(hist(w))
    assert {k:den*x for k,x in out.items()}==wanted
K={1:44,2:33,3:26,4:20}
N={(s,0):167+5*(i-1) for i,s in K.items()}
baseline=data('refute180/step186/static187.json')['layers']
assert data('../exact/data/machine179.json')['layers'][0]==baseline[0]
top,mid,_=baseline
T=routes(mid,187)
first=routes(top,179)
firstlaw=list(map(joint,top));midlaw=list(map(joint,mid))
def xint(x):
    assert x.denominator==1
    return int(x)
def weight6(y,a):
    freq=Counter(first[y,-1]);freq.update(first[y,a])
    return freq
assert len(top)==126 and len(mid)==179
mu={}
for y,g in enumerate(Y):
    middle({y:1},firstlaw,g)
    for a in A:
        freq=weight6(y,a)
        middle(freq,midlaw,g+(a,))
        mu[g+(a,)]=dict((s,xint(672*v)) for s,v in freq.items())
assert len(mu)==630
assert len({tuple(dist.get(s,0) for dist in mu.values()) for s in range(179)})==179
for z,target_label in N.items():
    assert T[z]=={target_label:F(25,41)}
    assert not any(target_label in r for t,r in T.items() if z!=t)
print('PASS steps 6,7, full six-state signatures distinct, exclusive old N labels',flush=True)
def expected(w,b): # 2016 times the deficit, at all 16 corners
    if len(set(w))==4 and w.count(0)>=2:
        i=next(i for i in I if i not in w)
        return tuple(w.count(0)*((16+2*(j-4==i) if b==0 else 7 if b==i else 8)+8*(i==k)) for k,j in grid)
    res=0
    if len(set(w))==5:
        r=next(i for i in A if w.count(i)==2)
        if r==0:res=136 if b==0 else 24
        elif b==r:res=64 if w[-1] in (0,r) else 32
    return (res,)*16
def prep(row):
    ans=Z
    mins={}
    for v in X:
        reads=[row.get((c,idx[hist(v+(c,))]),Z) for c in A]
        # An affine difference is nonnegative on the product iff its minimum
        # on each simplex, plus its constant term, is nonnegative.
        winners={c for c,r in enumerate(reads) if all(floor(add(t,mul(-1,r)))>=0 for t in reads)}
        assert winners
        mins[v]=winners
        ans=add(ans,reads[min(winners)])
    return ans,mins
def axes_of_change(row):
    obs=defaultdict(lambda:Z)
    for (a,y),v in row.items():
        for c in (A if a<0 else [a]):obs[c,y]=add(obs[c,y],v)
    return {d for d in (1,5) if any(len(set(u[d:d+4]))>1 for u in obs.values())}
def check(name,quota):
    doc=data('slicelower/'+name+'.json')
    tab=data('slicelower/'+name+'-axes.json')
    top0,mid0,last=doc['layers']
    assert doc['k']==5 and top0==top and len(mid0)==179 and len(last)==187
    assert list(map(joint,mid0))==midlaw
    tr=routes(mid0,187)
    affected={z for z in T if tr[z]!=T[z]}
    # Two h rows can be restored by a row-wise permutation. Each such pair
    # requires breaking many unaffected rows under a common permutation.
    permutable={z for z in affected if sorted(tr[z].values())==sorted(T[z].values())}
    assert permutable==({(21,-1)} if name in ('three16','five15') else {(21,-1),(34,-1)} if name=='seven14' else set())
    for z in sorted(permutable):
        donor,dest=(129,127) if z==(21,-1) else (131,128)
        assert [l for l,m in T[z].items() if m==tr[z][donor]]==[dest]
        broken={y for y in T if y not in N and y not in affected and tr[y].get(donor,0)!=T[y].get(dest,0)}
        assert len(broken)>len(permutable)
        print('row permutation restoring',z,'requires',donor,'->',dest,'breaks >=',len(broken),'old non-N rows')
    special=sorted(set(N)&affected)
    b=len(affected)-len(special)
    assert (len(special),b)==quota
    raw=[{k:(v,)+(F(0),)*8 for k,v in joint(r).items()} for r in last]
    seen=set()
    for t,l,a,y,*vs in tab:
        assert t==1 and len(vs)==8 and (a,y) in raw[l] and (l,a,y) not in seen
        seen.add((l,a,y));v=tuple(map(F,vs))
        assert not sum(v[:4]) and not sum(v[4:])
        raw[l][a,y]=(raw[l][a,y][0],)+v
    D=lcm(*(x.denominator for law in raw for r in law.values() for x in r),
          *(t.denominator for row in tr.values() for t in row.values()))
    row=[{key:tuple(xint(x*D) for x in v) for key,v in m.items()} for m in raw]
    assert all(floor(v)>=0 for r in row for v in r.values())
    for r in row:
        for c in A:
            assert tuple(sum(u[j] for (a,_),u in r.items() if a in (-1,c)) for j in range(9))==(D,)+(0,)*8
    pre,minimum=zip(*(prep(r) for r in row))
    trD={z:{l:xint(D*t) for l,t in g.items()} for z,g in tr.items()}
    den=672*D*D
    totals=[0]*16
    for w,freq in mu.items():
        mult=120//prod(factorial(w[:5].count(c)) for c in A)
        for a in A:
            memory=Counter()
            for s,m in freq.items():
                for tag in (-1,a):
                    for l,t in trD[s,tag].items(): memory[l]+=m*t
            old=Z
            out=defaultdict(lambda:Z)
            for l,m in memory.items():
                old=add(old,mul(m,pre[l]))
                for key,v in row[l].items():out[key]=add(out[key],mul(m,v))
            ideal,n,peak=target(hist(w+(a,)))
            assert n==56 and set(out)==set(ideal)
            assert all(mul(n,out[key])==(den*t,)+(0,)*8 for key,t in ideal.items())
            loss=tuple(36*peak*den-2016*x for x in corners(old))
            assert loss==tuple(den*x for x in expected(w,a))
            for j,m in enumerate(loss):totals[j]+=mult*m
    assert {F(x,2016*5**7*den) for x in totals}=={F(48,15625)}
    moving=list(map(axes_of_change,row))
    restored={}
    # A stronger test than checking the corners of the new averaged row:
    # one old-part minimizer works for every donor AND both full simplices.
    for z in special:
        l=N[z]
        assert l in tr[z] and sum(tr[z].values())==F(25,41)
        assert not any(l in tr[y] for y in tr if y!=z)
        assert all(any(k in tr[y] for y in tr if y not in N) for k in set(tr[z])-{l})
        assert all(set.intersection(*(minimum[k][v] for k in tr[z])) for v in X)
        vrow=defaultdict(lambda:Z)
        mix=Z
        for k,t in trD[z].items():
            mix=add(mix,mul(t,pre[k]))
            for key,entry in row[k].items():vrow[key]=add(vrow[key],mul(t,entry))
        assert prep(vrow)[0]==mix
        restored[l]=axes_of_change(vrow)
    result=[]
    for mask in product((False,True),repeat=len(special)):
        revert={N[z] for z,yes in zip(special,mask,strict=True) if yes}
        after=[restored[l] if l in revert else m for l,m in enumerate(moving)]
        p,q,total=(sum(1 in m for m in after),sum(5 in m for m in after),sum(bool(m) for m in after))
        s=len(special)-len(revert)
        assert (p,q,total)==(max(18,19-s) if b==0 else max(18-s,17-b,14),8,21)
        result.append((s,b,p))
    print('PASS',name,'edits',sorted(affected),'common all donors for',len(special)*70,'old parts, 3150 x 16 profiles, prices',sorted(set(result)),flush=True)
    return result
allcases=[]
for name,cap in [('fixed19',(0,0)),('one18',(1,0)),('three16',(2,1)),('five15',(3,2)),('seven14',(4,3))]:
    allcases.extend(check(name,cap))
assert len(allcases)==31
choices=set(allcases)
for S,B in product(range(5),range(4)):
    attainable=min(p for s,b,p in choices if s<=S and b<=B)
    bound=max(18,19-S) if B==0 else max(18-S,17-B,14)
    assert attainable==bound
for k in range(11):
    price=min(p for s,b,p in choices if s+b<=k)
    assert price==max(14,19-k,(36-k)//2)
    assert (min(4,(k+1)//2),min(3,k//2),price) in choices
print('PASS all 31 independent restorations, 20 truncated quota pairs and total prices',flush=True)
