"""Check the extra ingredients of Section 5.4 onwards from the original JSONs.
No source imports. Use nice -n 15 python3 -IBS independent.py.
The linear solve is over characteristic zero, the finite case tests exact.
This script does not check the analytic linear-algebra arguments.
"""
import json, sys, os, platform
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement as multisets, permutations, product
from math import gcd, comb, prod, lcm
from pathlib import Path
assert __debug__
if not __debug__: raise RuntimeError("assertions required")
print(sys.version, platform.platform(), os.nice(0) if hasattr(os,'nice') else None, flush=True)
data = Path(__file__).resolve().parents[2]
def inp(rel, prefix):
    raw = (data/rel).read_bytes()
    sig = sha256(raw).hexdigest()
    print(rel,sig,flush=True)
    assert sig.startswith(prefix)
    return json.loads(raw)
middle = inp("exact/data/machine179.json", "954bc17039052985")["layers"][0]
dual = {int(k):Q(v) for k,v in inp("constrained/mean-face.json", "58788c1d0eaf7947").items()}
A = tuple(range(5))
I = A[1:]
def word(*t): return tuple(sorted(t))
Y = list(multisets(A, 5))
X = list(multisets(A, 4))
U = {i:tuple(c for c in A if c!=i) for i in A}
K = {1:44, 2:33, 3:26, 4:20}
star = -1
prepared = -2
mult = lambda y: 120 // prod((1,1,2,6,24,120)[y.count(c)] for c in A)
def sub(z,y): return prod(comb(z.count(c),y.count(c)) for c in A)
@lru_cache(None)
def law(z):
    phi=min(sub(z,ui) for ui in U.values())
    # Match the coordinate order of the existing sparse certificate.
    ordered = dict.fromkeys(word(*t) for t in choose(z+(0,),5))
    ret={}
    for y in ordered:
        n = sub(z,y) + (phi if y==A else 0)
        if n: ret[star,y] = n
    for v in X:
        n = sub(z,v)
        for c in A:
            m = n-(phi if v==U[c] else 0)
            if m:ret[c,v] = m
    return phi,ret
mu = {}
groups = Counter()
for x,row in zip(Y,middle,strict=True):
    for c in A:
        raw = Counter({int(s):Q(v) for s,v in row['next_skip'].items()})
        raw.update({int(s):Q(v) for s,v in row['next_read'][c].items()})
        assert sum(raw.values())==1 and all(v>0 and (672*v).denominator==1 for v in raw.values())
        r = tuple(sorted((s,int(672*v)) for s,v in raw.items()))
        mu[x,c] = r
        for b in A:groups[b,word(*x,c,b),r] += mult(x)
pasts = dict.fromkeys((word(*x,c),r) for (x,c),r in mu.items())
assert len(groups)==1070 and sum(groups.values())==5**7
# Derive symbolwise constraints on k at the distinguished history.
allow={}
for z,r in pasts:
    support = {y for c,y in law(z)[1] if c==star}
    for s,_ in r: allow[s] = support if s not in allow else allow[s]&support
q = {i:word(0,*U[i]) for i in I}
for i,s in K.items():
    assert allow[s]=={q[i]}
    pre = dict(mu[A,0])
    assert [t for t in pre if q[i] in allow[t]]==[s]
    assert Q(56*672*law(word(*A,0))[1][star,q[i]],21*pre[s])==Q(896,41)
support = {}
for b,z,r in groups:
    tags = set(law(z)[1])
    for s,m in r:
        for j in (b,star):
            p = (s,j)
            support[p] = tags if p not in support else support[p]&tags
# Numbered variables here serve only to match the supplied dual convention.
var = [(s,) for s in range(179)]
by = {}
for e,tags in sorted(support.items()):
    by[e] = sorted(tags)+[(prepared,v) for v in X if all((c,v) in tags for c in A)]
    var.extend((*e,c,v) for c,v in by[e])
peak=len(var);var.append(())
num = {v:i for i,v in enumerate(var)}
assert len(num)==len(var)==39177
# Independently infer symbol symmetries from the 630 history laws.
columns = {s:frozenset((x,c,m) for (x,c),r in mu.items() for t,m in r if t==s) for s in range(179)}
states = {s:j for j,s in columns.items()}
assert len(states)==179
orb=list(range(len(var)))
for order in permutations(I):
    p=(0,)+order
    rel={v:word(*(p[a] for a in v)) for v in X+Y}
    label={s:states[frozenset((rel[x],p[c],m) for x,c,m in col)] for s,col in columns.items()}
    for j,key in enumerate(var):
        if not key: continue
        if len(key)==1: dest=label[key[0]]
        else:
            s,b,c,v=key
            dest=num[label[s],b if b<0 else p[b],c if c<0 else p[c],rel[v]]
        orb[j]=min(orb[j],dest)
assert len(set(orb))==2506
# Use the orbit-aggregated row dual directly. Its residual on an orbit
# forces every nonnegative original variable in the orbit to vanish.
raw_eq=[];uniq={};target=0
res=Counter()
constant=0
def emit(r,rhs,sense=0):
    global constant
    if not sense:raw_eq.append((r,rhs))
    projected=Counter()
    for j,v in r.items(): projected[orb[j]]+=v
    key=(rhs,sense,tuple(sorted((j,t) for j,t in projected.items() if t)))
    if key in uniq:return
    idx=uniq[key]=len(uniq)
    if idx in dual:
        f=dual[idx]
        assert sense!=2 or f<0
        for k,t in projected.items():res[k]-=t*f
        if not sense or f<0: constant+=rhs*f
for z,r in pasts:emit(dict(r),112*16*(6+law(z)[0]))
for e,tags in by.items():
    for c in A:
        v={num[(*e,b,x)]:112 for b,x in tags if b<0 or b==c}
        v[e[0]]=112 if e[1]!=star else -112
        emit(v,112*56 if e[1]!=star else 0)
for (b,z,r),weight in groups.items():
    phi,need = law(z)
    best = 35-5*phi
    rows={t:{} for t in need}
    paid={}
    for s,m in r:
        for t in (b,star):
            for c,y in by[s,t]:
                j=num[s,t,c,y]
                if c==prepared:
                    paid[j]=m
                    for a in A:rows[a,y][j]=m
                else:rows[c,y][j]=m
    for tag,n in need.items():emit(rows[tag],672*n)
    emit(paid,672*best,1)
    emit({peak:-112,**{j:-m for j,m in paid.items()}},-672*best,2)
    for j,m in paid.items():res[orb[j]]-=weight*m
    target+=672*weight*best
assert len(uniq)==3508 and len(raw_eq)==57799 and len(dual)==1360
assert all(v>=0 for v in res.values())
assert (target+constant)/(112*336*5**7)==Q(48,15625)
drop={j for j in range(len(orb)) if res[orb[j]]}
assert len(drop)==28318
print('orbit dual, forced zeros, seventh-law constraints',len(drop),len(raw_eq),flush=True)
# Fraction-free elimination with a static column order, then reduction
# of test identities to expressions in free variables and the constant.
rows=[]
for d,t in raw_eq:
    r={j:v for j,v in d.items() if j not in drop}
    if t:r[-1]=-t
    if r:rows.append(r)
del raw_eq
hits = Counter(j for row in rows for j in row)
pos={k:j for j,k in enumerate(sorted(range(peak+1),key=lambda j:(hits[j],j)))}
pos[-1]=peak+1
def cancel(row,pivot,j):
    u,v=row[j],pivot[j]
    g=gcd(u,v)
    u//=g;v//=g
    out={k:a*v for k,a in row.items()}
    for k,b in pivot.items():
        a = out.get(k,0)-u*b
        if a:out[k]=a
        else:del out[k]
    g=gcd(*out.values())
    if g>1:out={k:a//g for k,a in out.items()}
    return out
basis={}
def reduce_row(row,build=False):
    while row:
        if build:j=min(row,key=pos.__getitem__)
        else:
            js=[k for k in row if k in basis]
            if not js:break
            j=min(js,key=pos.__getitem__)
        if j not in basis:
            assert j!=-1
            if build:basis[j]=row
            break
        row=cancel(row,basis[j],j)
    return row
for row in sorted(rows,key=len):reduce_row(row,True)
assert len(basis)==9024
del rows
zero = drop|{j for j in basis if not reduce_row({j:1})}
def norm(d):return {j:v for j,v in d.items() if j not in zero and v}
def check(*pairs):
    r=Counter()
    for factor,z in pairs:
        for j,t in z.items():r[j]+=factor*t
    r=norm(r)
    g=lcm(*(v.denominator for v in r.values()))
    z=reduce_row({k:int(t*g) for k,t in r.items()})
    assert not z, (z,pairs)
one={-1:1}
def cell(e,c,v):
    j=num.get((*e,c,v))
    return {} if j is None or j in zero else {j:1}
def skip(e,y):return cell(e,star,y)
def prep(e,v):return cell(e,prepared,v)
sp={e:{(c,v) for c,v in tags if cell(e,c,v)} for e,tags in by.items()}
sp={e:r for e,r in sp.items() if r}
pure={e for e,r in sp.items() if all(c==prepared or (c==star and y!=A) for c,y in r)}
assert len(sp)==1049 and len(pure)==926
print('independent exact solve',len(basis),len(sp),len(pure),flush=True)
def subspace(rank_rows):
    """Integer row rank with no modular reduction."""
    pivots={}
    for row in rank_rows:
        row={k:t for k,t in row.items() if t}
        while row:
            j=max(row)
            if j in pivots:row=cancel(row,pivots[j],j)
            else:
                pivots[j]=row
                break
    return len(pivots)
def d(i,j):return word(0,0,i,j)
def edge(i,j):return d(*(set(I)-{i,j}))
def B(i):return (K[i],i)
def H():return (75,0)
def E(i):return (75,i)
def DD(i):return (132+2*i,star)
def LL(i,j):return (132+2*i,j)
def R(i,j):return (K[i]+1,j)
def qb(i):return R(i,i)
def skip2(i,j):return word(0,0,i,i,j)
def only(e,c):return {y for b,y in sp.get(e,()) if c==b}
def SP(e):return {p for p in sp.get(e,()) if p[0]<0}
blocks={i:{x for x in X if len(set(x))==3 and x.count(i)==2} for i in A}
edges=blocks[0]
allv=set.union(*blocks.values())
stars={j:{edge(i,j) for i in I if i!=j} for j in I}
@lru_cache(None)
def delta(e,v):
    ans=Counter({j:3 for j in prep(e,v)})
    for c in A:
        for j in skip(e,word(*v,c)):
            ans[j]-=1+v.count(c)
    return dict(ans)
@lru_cache(None)
def foot(e):return {v for v in allv if delta(e,v)}
def touches(e):return foot(e)&edges
# Histograms from the 911 groups using pure branches only.
zrows=defaultdict(set)
for b,z,r in groups:
    p={(s,t) for s,m in r for t in (b,star)}&sp.keys()
    if p<=pure:zrows[z].update(p)
assert len(zrows)==315
forbidden=[(word(i,*U[j]),word(i,i,k,k,l)) for i,j,k,l in permutations(I)]
good={z for z in zrows if all(not (sub(z,y) and sub(z,t)) for y,t in forbidden)}
assert len(good)==275
sel=set()
for z in good:
    cap={v for v in allv if sub(z,v)}
    if len(cap&edges)<=1 or cap<=edges:
        sel.add(z)
        assert any(cap&edges<=s for s in stars.values())
        assert all(foot(e)<=cap for e in zrows[z])
        for v in allv:
            assert 3*sub(z,v)==sum((1+v.count(c))*sub(z,word(*v,c)) for c in A)
supporting=set.union(*(zrows[z] for z in sel))
assert (len(sel),len(supporting))==(251,726)
assert subspace({y:sub(z,y) for y in Y} for z in sel)==125
N_hat=[(133,170),(135,174),(137,176),(139,177)]
M_hat=[65,62,60,88,71,69,92,79,73,94,81,76]
back={(s,star) for pair in N_hat for s in pair}
back|={(s+t,star) for s in M_hat for t in (0,1)}
back|={(K[j]+u,i) for i,j in permutations(I,2) for u in (3,4,5)}
assert all(not touches(e) for e in back)
preparedonly={e for e in pure if sp[e]<={(prepared,y) for y in U.values()}}
assert len(preparedonly)==20
pp=[]
for e in preparedonly:
    row={}
    for c,v in sp[e]:
        val=[t for t in (1,4) if not reduce_row({num[(*e,c,v)]:5,-1:-56*t})]
        assert len(val)==1
        row[v]=val[0]
    pp.append(row)
assert subspace(pp)==5
pool=set.union(*(zrows[z] for z in good))|back|preparedonly
pool|={(K[j]+u,i) for i,j in permutations(I,2) for u in (0,2)}
pool|={e for e in pure if touches(e)}
assert len(pool)==854 and pool<=pure
for e in pool:
    assert any(touches(e)<=s for s in stars.values())
    for i in I:
        if q[i] in only(e,star):
            assert touches(e)<=stars[i]
            assert only(e,star)&set(q.values())=={q[i]}
print('rank in characteristic zero 125+5, selected histograms, branches, pool',len(sel),len(supporting),len(pool))
uniform={(22,4),(75,star)}
ordinary=uniform|{E(j) for j in I}|{DD(j) for j in I}|{LL(i,j) for i,j in permutations(I,2)}
assert len(ordinary)==22 and all(not touches(e) for e in ordinary)
for i in I:
    forbidden=uniform|{p for j in I if j!=i for p in (E(j),DD(j))}|{LL(j,k) for j,k in permutations(set(I)-{i},2)}
    assert all(not SP(E(i))&SP(e) for e in forbidden)
    assert not skip(E(i),A) and not touches(E(i))
    assert foot(B(i))<=edges and foot(H())<=edges
    assert only(B(i),star)=={A}|{q[j] for j in I if i!=j}
    assert only(B(i),prepared)=={d(i,j) for j in I if i!=j}
    for v in allv-edges:
        check((1,delta(E(i),v)),(-3*int(v in blocks[i]),one))
        check((112,delta(E(i),v)),*((factor,delta((K[j]+u,i),v)) for j in I if i!=j for u,factor in [(0,41),(2,15)]))
    for j in set(I)-{i}:
        branch=(K[j],i)
        assert foot(branch)<=blocks[i]|stars[j]
        assert not touches((K[j]+2,i)) and not prep(branch,edge(i,j))
        affect={y for y in only(branch,star) if any(sub(y,v) for v in edges)}
        assert affect=={q[j]}|{skip2(i,x) for x in set(I)-{i,j}}
        check((41,skip(branch,q[j])),(41,skip(B(i),q[j])),(-336,one))
    for v in edges:
        check((1,delta(H(),v)),(-3,one))
        check((41,delta(B(i),v)),(336,one),*((41,delta((K[j],i),v)) for j in I if j!=i))
    check(*((41,skip(B(i),q[j])) for j in I if j!=i),*((41,prep(B(i),d(i,j))) for j in I if j!=i),(41,{K[i]:1}),(-1568,one))
print('E, H, B and arrow premises, 96 E-to-C tests and 96 direct block checks')
for i,j,x,l in permutations(I):
    for pair in [{q[j],skip2(i,x)},{skip2(i,x),skip2(i,l)}]:
        assert all(not pair<=only(e,star) for e in supporting|back|preparedonly)
        assert all(not all(sub(z,y) for y in pair) for z in sel)
        assert all(not pair<=only(e,star) for e in {B(t) for t in I}|{(K[j],t) for t in I if t not in (i,j)})
print('paired skips excluded on every required branch')
# Use the delta+S definition in every target. Confirm the literal printed
# expression term by term, with all four summands, before substituting k.
def formula(a,b,u,v):
    assert set((a,b,u,v))==set(I)
    r=R(a,b)
    assert touches(r)<=stars[a]
    assert only(r,a)=={U[a]} and not skip(r,A) and U[0] not in only(r,0)
    assert all(U[c] not in only(r,c) for c in A if c!=a)
    for t in set(I)-{a,b}:
        for c in A:
            assert only(r,c)==only(R(a,t),c)
            for y in only(r,c):check((1,cell(r,c,y)),(-1,cell(R(a,t),c,y)))
    for i in I:
        for e in {(K[i],star),(K[i],0),R(i,0),qb(i),B(i),H()} |ordinary|{R(i,x) for x in I if x not in (i,b)}:
            assert skip2(b,u) not in only(e,star)
    tagged=Counter(delta(r,d(b,u)))
    tagged.update(skip(r,q[a]))
    target=Counter({j:3 for j in prep(r,d(b,u))})
    target.update({j:-2 for j in skip(r,skip2(b,u))})
    assert tagged==target and target
    assert touches((K[v],a))<=stars[v] and (K[v],a) in pool
    assert {d(a,u),d(b,u)}=={edge(b,v),edge(a,v)}
    return [(123,prep(B(b),d(a,b))),(92,tagged),(138,skip(R(b,a),q[b])),(138,prep(qb(b),d(u,v))),(138,prep(qb(b),U[b])),(336,one),(-82,delta((K[v],a),d(a,u))),(328,delta((K[v],a),d(b,u)))]
raw=0; distinct=set()
for i,j,k,l in permutations(I):
    terms=[]
    for a,b in permutations((i,j)):
        for u,v in permutations((k,l)):terms+=formula(a,b,u,v)
    for t in (k,l):terms.extend([(-246,{K[t]:1}),(5376,one)])
    check(*terms)
    raw+=1
    acc=Counter()
    for c,vec in terms:
        for key,t in vec.items():acc[key]+=c*t
    distinct.add(frozenset(acc.items()))
assert raw==24 and len(distinct)==6
print('raw final identities, distinct after pair order',raw,len(distinct))
# Count with the stated small-h inequalities, no previous h=3 exclusions.
survive=defaultdict(set)
tiny=defaultdict(set)
for ranks in product((4,5,6),repeat=4):
    k=ranks.count(4)
    for h in range(7):
        if k and h<2:continue
        for z in range(8):
            if h+z<3 or k and h==2 and z<2 or k==4 and h==2 and z<3:continue
            for f in range(5-k):
                for m in range(130+sum(ranks)+h,154):
                    budget=153-m-z
                    if 2*budget<k+f or (f and 2*budget==k+f):continue
                    if 2*(budget-int(k%2==0 and z==0))<k:continue
                    if h<=2 and z<=3:tiny[h,k,z].add((m,f))
                    if h<=2 and (h,z)!=(2,3):continue
                    sigma=m-150+k-h
                    survive[k,m,h,z,sigma].add(f)
assert all(f==0 for opts in tiny.values() for _,f in opts)
assert set(tiny)=={(0,0,3),(1,0,2),(2,0,1),(2,2,2),(2,3,2),(2,4,3)}
print('small h cases',dict(sorted(tiny.items())))
assert len(survive)==15
assert {row for row,fs in survive.items() if fs!={0}}=={(2,151,3,0,0),(3,150,3,0,0)}
for (k,m,h,z,s),fs in sorted(survive.items()):
    assert min(fs)==0 and max(fs)<=1
    print('k m h z sigma f',k,m,h,z,s,fs)
    if z==0 and s==0:
        assert max(fs)==0 or h==3
    elif h==3:
        if z>0:assert fs=={0}
        if z==2:assert s==0 and k==4
        if s>0:assert s==1 and (k==3 and z==0 or k==4 and z<=1)
    else:assert (k,m,h,z,s) in {(4,148,2,3,0),(4,150,4,1,0)}
# A direct test of the available basis supports in h=3 with three
# split dimensions. Templates are center singletons or two-point axes.
E2={frozenset(e) for e in choose(I,2)}
C4={frozenset((i,)) for i in I}
def supported(x):return {e for e in E2 if x<=e}
base3=set()
for basis3 in multisets(list(E2|C4),3):
    if set.union(*(supported(x) for x in basis3))!=E2:continue
    a=[x for x in basis3 if len(x)==2]
    c=[next(iter(x)) for x in basis3 if len(x)==1]
    if a:assert len(a)==1 and set(c)==set(I)-a[0]
    else:assert len(set(c))==3
    base3.add(tuple(sorted(c)))
assert len(base3)==10
print('h=3 labelled center-or-axis covers',len(base3))
# h=4 enumerate multisets of four directions and all subfamilies
# of the selected centers that supply the constant. Check against all
# labelled permutations of the two predicted patterns, without quotient.
passed=set()
for directions in multisets(list(E2|C4),4):
    axes=frozenset(e for e in directions if len(e)==2)
    centers=Counter(next(iter(e)) for e in directions if len(e)==1)
    if len(axes)+sum(centers.values())!=4:continue
    if not all(any(i in e for e in axes) or set(centers)-{i} for i in I):continue
    if any(n>sum(i in e for e in E2-axes) for i,n in centers.items()):continue
    for cnt in range(1,4):
        for active in choose(centers,cnt):
            if any(not (e & set(active)) for e in E2-axes):continue
            normalized={i for i in active if centers[i]==1 and any(i in e and not e<=set(active) for e in E2-axes)}
            if any(e<=normalized for e in E2-axes):continue
            passed.add((axes,tuple(centers[i] for i in I),frozenset(active)))
expected=set()
for a,b,c,t in permutations(I):
    pair=frozenset((a,b)); pair2=frozenset((c,t))
    expected.add((frozenset((pair,)),tuple((i in pair2)+(i==t) for i in I),pair2))
    expected.add((frozenset((pair,pair2)),tuple(int(i in pair2) for i in I),pair2))
assert passed==expected and len(passed)==18
print('h=4 labelled patterns',len(passed),'two permutation types')
print('PASS independent finite tests for the proposed insert')
# Extra cross-check on the inherited profile increment for the first simplex.
degree_tests=0
for i in I:
    prefix=word(0,0,*U[i])
    assert prefix.count(0)==3
    for b in set(I)-{i}:
        z=word(*prefix,b)
        assert not law(z)[0]
        matches=[mu0 for b0,z0,mu0 in groups if (b0,z0)==(b,z)]
        assert matches
        for r in matches:
            terms=[(112*(6*35-2),one)]
            terms.extend((-m,prep((s,t),v)) for s,m in r for t in (b,star) for v in only((s,t),prepared))
            terms.extend((-123,cell((K[i],star),i,edge(i,j))) for j in I if j!=i)
            check(*terms)
            degree_tests+=1
equality=Counter()
for n in range(3,7):
    for graph in choose(E2,n):
        if set.union(*(set(e) for e in graph))!=set(I):continue
        for dcnt in range(4):
            for deferred in choose(I,dcnt):
                m_needed=0
                for j in I:
                    neigh={i for i in I if frozenset((i,j)) in graph}
                    m_needed+=sum(i in deferred for i in neigh)+int(bool(neigh-set(deferred)))
                total=12+4-dcnt+m_needed
                assert total>=19
                if total==19:
                    assert n==3
                    equality[tuple(sorted(sum(i in e for e in graph) for i in I))]+=1
assert equality=={(1,1,1,3):32,(1,1,2,2):72}
print('profile equations, equality cases',degree_tests,equality)
print('COMPLETE')
