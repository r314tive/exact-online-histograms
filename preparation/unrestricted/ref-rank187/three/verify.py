"""Small exact read-only check of labelled laws, reachability and two witnesses.
Use from U with python3 -IBS ref-rank187/three/verify.py.
Does not import project code, run LP or verify all sampler constraints.
"""
from pathlib import Path
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product,combinations
from functools import lru_cache
from hashlib import sha256
import sys,os,platform,json,gzip
assert __debug__
print(platform.system(),platform.release(),platform.machine(),sys.version.split()[0], 'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
root=Path(__file__).resolve().parents[2]
A=tuple(range(5))
Y=list(combinations_with_replacement(A,5))
def word(*v):return tuple(sorted(v))
index={v:j for j,v in enumerate(Y)}
I=A[1:]
K={1:44,2:33,3:26,4:20}
def U(i):return tuple(v for v in A if v!=i)
def unique(pairs):
    res=dict(pairs)
    assert len(res)==len(pairs)
    return res
def file(name):
    raw=(root/name).read_bytes()
    print(sha256(raw).hexdigest(), name)
    return raw
for name in ['stop-seven/displaced.tex','moving19/face.py','moving19/block.py','stop-seven/plateau.tex','moving19/transfer.py']:
    file(name)
first_raw=file('../exact/data/machine179.json')
assert sha256(first_raw).hexdigest()=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
first=json.loads(first_raw,object_pairs_hook=unique)['layers'][0]
def mu6(row,c):
    out=Counter()
    for part in [row['next_skip'],row['next_read'][c]]:
        for key,v in part.items():
            assert Q(v)>0
            out[int(key)]+=Q(v)
    assert sum(out.values())==1
    return out
assert {k for row in first for c in A for k in mu6(row,c)}==set(range(179))
samples={}
for s,x in [(3,4),(4,3)]:
    w=(0,1,1,2,2,x)
    v=mu6(first[index[w[:5]]],x)
    assert v[K[s]+2]==Q(40,672)
    samples[s]=v
    prefix=(*w,2)
    counts=lambda r:Counter(word(*z)for z in combinations(prefix,r))
    n4,n5=counts(4),counts(5)
    a=(0,2,2,x)
    assert n4[a]==3 and n4[(2,2,3,4)]==0
    assert sum((1+a.count(b))*n5[word(*a,b)] for b in A)==3*n4[a]
    assert n5[(0,0,2,2,x)]==0
    print('hist', w, 'sixth states (in 1/672)', sorted((i,int(672*r)) for i,r in v.items()), 'a', a, 'N(a)', n4[a])
# Scalar encoding is a+b sqrt(M); additive comparisons only for the paired coefficients.
@lru_cache(None)
def terms(t):
    nums=t.split('~')
    assert len(nums)in [1,2]
    return Q(nums[0]),Q(nums[1])if len(nums)==2 else Q()
def pos(ab,m):
    a,b=ab
    if not b:return a>0
    assert m
    if b>0:return a>=0 or a*a<m*b*b
    return a>0 and a*a>m*b*b
def combine(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
zero=(Q(),)*18
def bare(row,prefix=''):
    yield -1,row[prefix+'skip']
    yield from enumerate(row[prefix+'read'])
def law(row,l,axes):
    parts={}
    out={}
    for c,dist in bare(row):
        for j,t in dist.items():
            y=int(j)
            assert c==-1 or c in Y[y]
            v=(*terms(t),*axes.pop((l,c,y),zero[2:]))
            parts[c,y]=v
            for b in A if c<0 else [c]:
                out[b,y]=combine(out.get((b,y),zero),v)
    for c in A:
        assert tuple(map(sum,zip(*(v for (b,y),v in out.items()if b==c))))==(1,*zero[1:])
    for y in {y for b,y in parts}:
        assert any((c,y)not in parts for c in A)
    key=tuple(sorted((b,y,v) for (b,y),v in out.items()if any(v)))
    return key,parts
def G(row,x):
    def delta(v):
        sk=[];pr=[]
        for c in A:
            y=index[word(*v,c)]
            def qty(b):
                val=row.get((b,y),zero)
                assert not any(val[1:])
                return val[0]
            sk.append((1+v.count(c))*qty(-1))
            pr.append(qty(c))
        return 3*min(pr)-sum(sk)
    return delta((0,2,2,x))-delta((2,2,3,4))
def choose(name):
    data=gzip.decompress(file(name+'.json.gz'))
    doc,cols=json.loads(data,object_pairs_hook=unique)
    a,b,t=doc['layers']
    assert a==first and len(b)==179
    m={'moving21/end':22,'moving21/join':9105}.get(name)
    reached=set()
    for r in b:
        for c,d in bare(r,'next_'):
            for j,x in d.items():
                assert pos(terms(x),m)
                reached.add(int(j))
    assert reached==set(range(len(t)))
    ax={}
    for lev,l,c,y,*u in cols:
        assert lev==1 and len(u)==8 and (l,c,y)not in ax
        vec=tuple(x for v in u for x in terms(v))
        assert all(sum(vec[k:h:2])==0 for k,h in [(0,8),(1,8),(8,16),(9,16)])
        ax[l,c,y]=vec
    mobp=set();mobq=set()
    lawids={};parts={};nonzero={}
    for l,row in enumerate(t):
        key,P=law(row,l,ax)
        if any(any(v[2:10]) for b0,y,v in key):mobp.add(l)
        if any(any(v[10:]) for b0,y,v in key):mobq.add(l)
        lawids[l]=key
        parts[l]=P
        z=(G(P,3),G(P,4))
        if any(z):nonzero[l]=z
    assert not ax
    assert (len(mobp),len(mobq),len(mobp|mobq))==(14,8,21)
    frozen={l:X for l,X in lawids.items()if l not in mobp|mobq}
    assert not (mobp|mobq)&set(nonzero)
    print(name, 'reached',len(reached),'stationary',len(frozen),'unique',len(set(frozen.values())),
          'unique all',len(set(lawids.values())), 'G',[(l,str(v),str(w)) for l,(v,w)in nonzero.items()])
    return frozen,lawids,parts,b,nonzero
def compare(old,new):
    a=Counter(old.values());b=Counter(new.values())
    diff=a-b;rev=b-a
    return sum((a&b).values()),[i for i,j in old.items()if j in diff],[i for i,j in new.items()if j in rev]
def change34(key):
    flip=lambda i:{3:4,4:3}.get(i,i)
    return tuple(sorted((flip(c),index[word(*map(flip,Y[y]))],v)for c,y,v in key))
old=None
movers={}
for p in sorted((root/'moving21').glob('*.json.gz')):
    if p.name.endswith('-sol.json.gz'):continue
    tag='moving21/'+p.name[:-8]
    frozen,allkeys,parts,_,g=choose(tag)
    assert not g
    if old is None:
        old=frozen
        oldparts=parts
    assert old==frozen and set(frozen)==set(range(166))|{187}
    movers[tag]={i:v for i,v in allkeys.items()if i not in frozen}
assert len(old)==len(set(old.values()))==167
for tag in ['moving19/two','moving19/target','moving19/d14','moving19/right','beta19/end']:
    new,allkeys,parts,mid,gs=choose(tag)
    print('stationary overlap', compare(old,new))
    print('stationary overlap swapping symbols 3 and 4',compare({i:change34(v)for i,v in old.items()},new)[0])
    newmov={l:v for l,v in allkeys.items()if l not in new}
    print('matched moving product laws',[(key.split('/')[1],compare(M,newmov)[0]) for key,M in movers.items()])
    if tag!='moving19/two':continue
    assert len(new)==len(set(new.values()))==168
    assert set(new)==set(old)|{188}
    relabel={26:166,166:26,46:167,167:46}
    frozen2={relabel.get(l,l):v for l,v in new.items()}
    assert len(set(old)&set(frozen2))==165
    assert all(old[i]==frozen2[i] for i in set(old)&set(frozen2))
    print('swap (26 166)(46 167): every slot stationary in both agrees, intersection size',len(set(old)&set(frozen2)))
    print('matched moving IDs vs thirteen',[(k,l) for k,v in movers['moving21/thirteen'].items() for l,u in newmov.items() if v==u])
    assert compare(old,new)==(165,[26,46],[26,46,188])
    assert gs=={26:(Q(-3,2),0),46:(-1,0),188:(3,0)}
    for l,weight in [(26,Q(1,3)),(46,Q(1,4))]:
        for c,y in set(oldparts[l])|set(parts[l])|set(parts[188]):
            orig=oldparts[l].get((c,y),zero)
            assert orig==tuple((1-weight)*x+weight*z for x,z in zip(parts[l].get((c,y),zero),parts[188].get((c,y),zero)))
    print('old26=2/3 new26 + 1/3 new188, old46=3/4 new46 + 1/4 new188')
    def inp(s,b):
        return {int(i):Q(z) for i,z in (mid[s]['next_skip']if b<0 else mid[s]['next_read'][b]).items()}
    for lawid,s,b,old_weight,share in [(26,9,3,Q(3,28),Q(1,3)),(46,22,2,Q(1,5),Q(1,4))]:
        dist=inp(s,b)
        assert dist[lawid]>(1-share)*old_weight and dist[188]>share*old_weight
        a,b0=dist[lawid],dist[188]
        a1,b1=a-(1-share)*old_weight,b0-share*old_weight
        assert a+b0==a1+b1+old_weight
        print('if cap relaxed, reinstate old law',lawid,'on',(s,b),'by replacing weights',str(a),str(b0),'with',str(a1),str(b1),str(old_weight))
    def cell(l,c,y,p,q):
        z=parts[l].get((c,y),zero)
        assert not any(z[1::2])
        return z[0]+z[2*p]+z[8+2*q]
    def prep(l,v,p,q):return min(cell(l,c,index[word(*v,c)],p,q) for c in A)
    def weighted(s,b,v,p,q):return sum(i*prep(l,v,p,q) for l,i in inp(s,b).items())
    def tv(l,c,pos):
        seqs=[tuple(v[k:k+8:2]) for b,y,v in allkeys[l]if c==b for k in [pos]]
        return max(sum(abs(u[i]-u[j]) for u in seqs)for i,j in combinations(range(4),2))/2
    L=max(tv(l,c,2)for l in allkeys for c in A)
    print('L_p',L,'D',2/L)
    assert 2/L==Q(61,6)
    for s,x in [(3,4),(4,3)]:
        k=K[s]
        # Determine D without using any label numbering.
        ds={l for l in inp(k,0)if l not in new and all(l in inp(k+1,b) for b in I if b!=s)}
        assert len(ds)==1
        D,=ds
        d=Q(123,2)*inp(k,0)[D]
        assert all(69*inp(k+1,b)[D]==d for b in I if b!=s)
        betas={d*prep(D,U(s),p,q)-69*weighted(k+1,s,U(s),p,q)for p,q in product(I,repeat=2)}
        assert betas=={Q(47,8)}
        P=Q(45,2)*weighted(k+2,2,(0,2,2,x),1,1)
        print('s',s,'beta',str(next(iter(betas))),'P_ax(c_s)',P,'D label',D)
        dist=Counter()
        for state,mu in samples[s].items():
            for b in [-1,2]:
                for l,f in inp(state,b).items():dist[l]+=mu*f
        assert sum(dist.values())==1
        print('hist nonzero G_x weights',[(l,str(v),str(gs[l][x-3])) for l,v in dist.items()if l in gs and gs[l][x-3]])
        assert sum(v*gs.get(l,(0,0))[x-3] for l,v in dist.items())==0
        if x==3:
            assert dist[26]==0 and dist[188]>0 and dist[46]>0
            assert inp(k,2)[26]>0 and inp(k+2,2)[188]>0
            assert dist[188]==Q(1,28) and dist[46]==Q(3,28)
            print('nonzero G role: positive (22,2)->188',inp(22,2)[188],'negative (20,2)->26',inp(20,2)[26])
    centers={(i,s) for i,k in K.items() for s in I if s!=i
             if not sum(weighted(k+2,s,word(0,s,s,x),p,q)
                        for x in I if x not in [s,i] for p,q in product(I,repeat=2))}
    print('centre pairs',sorted(centers))
    assert centers=={(1,2),(1,3),(1,4)}
print('PASS')
