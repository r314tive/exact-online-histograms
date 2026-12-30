"""Standalone endpoint replay and four-label perturbation certificate.
Inputs: machine179.json and one endpoint table with its axes.
Run as python3 -IBS endpoint.py. Never writes those inputs.
"""
from pathlib import Path
import math, json, os, sys, platform
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
assert __debug__
print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
here=Path(__file__).resolve().parent
def read(p, digest):
    def unique(kv):
        assert len(dict(kv))==len(kv)
        return dict(kv)
    obj=p.read_bytes()
    assert sha256(obj).hexdigest()==digest
    print(p.name,digest,flush=True)
    return json.loads(obj,object_pairs_hook=unique)
A=tuple(range(5)); I=A[1:]
Y=list(combinations_with_replacement(A,5))
X=list(combinations_with_replacement(A,4))
join=lambda v,c:tuple(sorted((*v,c)))
index={(v,c):Y.index(join(v,c))for v in X for c in A}
inverse={(c,y):v for (v,c),y in index.items()}
machine=read(here.parents[1]/'exact/data/machine179.json','954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0')
d=Q(69,4)
if sys.argv[1:2]==['--sample']:
    import runpy
    assert len(sys.argv)==4
    d,delta=map(Q,sys.argv[2:])
    print('Sample d',d,'delta',delta)
    raw,axes=runpy.run_path(str(here/'family.py'))['make'](d,delta)
elif sys.argv[1:]==['flat']:
    raw=read(here/'flat.json','caf049ad10e08ae4833f184c3ebf6d57eb304e94d5e08946ee9472bdbb657a0b')
    axes=read(here/'flat-axes.json','6497ab1c4fd8c03069171afc12a92858cb9cc6ebc9e19f36c58dbd129eeb65f3')
else:
    assert not sys.argv[1:]
    raw=read(here.parent/'read-one/skip.json','6f10814812be69d095d04d3ed160984f64c8a3b56906238a498015804d9baf26')
    axes=read(here.parent/'read-one/skip-axes.json','424e49e0eee179856b3a3bf359cb08a782170f522620a5812eb10aa564c59d0e')
l6,l7,l8=raw['layers']
assert len(l6)==126 and len(l7)==179 and len(l8)==187 and raw['k']==machine['k']==5
assert l6==machine['layers'][0]
def compact(row,x=''):
    assert len(row[x+'read'])==5
    rr={}
    for c,tab in enumerate([row[x+'skip'],*row[x+'read']],-1):
        for y,z in tab.items():
            val=Q(z)
            assert val>0 and str(int(y))==y
            if not x:
                assert 0<=int(y)<126
                if c>=0:assert (c,int(y)) in inverse
            rr[c,int(y)]=val
    return rr
laws=[[compact(r) for r in ll]for ll in (l6,l7,l8)]
tr=[[compact(r,'next_') for r in ll] for ll in (l6,l7)]
slope={}
for code,l,c,y,*arr in axes:
    assert code==1 and 0<=l<187 and (c,y) in laws[2][l] and (l,c,y) not in slope
    zz=tuple(map(Q,arr))
    assert len(zz)==8 and sum(zz[:4])==sum(zz[4:])==0
    slope[l,c,y]=zz
D=math.lcm(1200,*(val.denominator for rr in laws+tr for row in rr for val in row.values()),
           *(val.denominator for vec in slope.values()for val in vec))
def scale(z):
    x=z*D
    assert x.denominator==1
    return x.numerator
for rr in laws+tr:
    for row in rr:
        for k in row:row[k]=scale(row[k])
def branch(row,c):return {y:x for (j,y),x in row.items()if j==c and x}
def obs(row,c):
    out=Counter(branch(row,-1))
    out.update(branch(row,c))
    return out
def common(rr):
    keys=set.intersection(*(set(tab) for tab in rr))
    return {k:min(tab[k] for tab in rr) for k in keys}
def oldmass(row,v):return min(row.get((c,index[v,c]),0)for c in A)
def prepare(row):return sum(oldmass(row,v)for v in X)
def norm(row):
    assert min(row.values())>=0
    rr=[obs(row,c) for c in A]
    assert all(sum(tab.values())==D for tab in rr)
    assert common(rr)==branch(row,-1)
def mix(mu,table):
    out=Counter()
    for j,w in mu.items():
        for key,v in table[j].items():out[key]+=w*v
    return out
for cnt,rows,coeff in zip((179,187),laws,tr):
    for law,T in zip(rows,coeff,strict=True):
        norm(law)
        for c in (-1,*A):
            assert sum(branch(law,c).values())==sum(branch(T,c).values())
        assert all(0<=l<cnt for c,l in T)
print('unit',D,'PASS first two levels and transition masses')
corners=list(product(I,I))
tab={}; prepared={}
for p,q in corners:
    t=[]
    for l,row in enumerate(laws[2]):
        w=row.copy()
        for (c,y) in row:
            v=slope.get((l,c,y))
            if v:w[c,y]+=scale(v[p-1]+v[q+3])
        norm(w)
        t.append(w)
    tab[p,q]=t
    prepared[p,q]=list(map(prepare,t))
for l,row in enumerate(laws[2]):
    norm(row)
    for v in X:
        cols=[(c,index[v,c]) for c in A]
        assert any(all(tab[k][l].get(x,0)==oldmass(tab[k][l],v)for k in corners)for x in cols)
print('PASS all 16 corners, 13090 simultaneous old-part minima')
# Exact TV on the entire product for affine responses. Differences of
# corners include every pair of simultaneous edge directions.
def dist(x,y):
    return Q(sum(abs(x.get(z,0)-y.get(z,0))for z in set(x)|set(y)),2*D)
Lp={};Lq={};L={}
for l in range(187):
    mv=[0,0,0]
    for c in A:
        zz={k:obs(tab[k][l],c) for k in corners}
        for x,y in combinations(corners,2):
            t=dist(zz[x],zz[y])
            mv[2]=max(mv[2],t)
            if x[0]==y[0]:mv[1]=max(mv[1],t)
            if x[1]==y[1]:mv[0]=max(mv[0],t)
    for key,vals in enumerate((Lp,Lq,L)):
        if mv[key]:vals[l]=mv[key]
assert len(Lp)==14 and len(Lq)==8 and len(L)==21 and set(Lp)&set(Lq)=={168}
expectedP=max(Q(11,6)/(d-4),Q(23,6)/d)
assert (max(Lp.values()),max(Lq.values()),max(L.values()))==(expectedP,Q(3,4)/(Q(75,2)-d),expectedP)
print('PASS price and sensitivity',[(len(t),str(max(t.values())))for t in (Lp,Lq,L)])
print('p maximizers',[z for z in Lp if Lp[z]==expectedP])
# Independent high-Lq extension. Shift each old-part pair in the same way
# for all five inputs. The smallest normalized old-part preparation gives
# a certified radius simultaneously for all parameter pairs.
drift_ratio=(Q(75,2)-5*max(Q(1),3*d/23))/45
H={172:Q(1),177:Q(-1),173:-drift_ratio,178:drift_ratio}
T1=(0,0,0,1);T4=(0,0,0,4)
if d==Q(69,4):
    for l,coef in H.items():
        assert l not in Lp and Lq[l]==abs(coef)/35
        radius=min(Q(oldmass(tab[k][l],v),D)/abs(coef) for v in (T1,T4) for k in corners)
        print('label',l,'coefficient',coef,'radius',radius)
        assert radius>=Q(1,100)
        assert any(obs(tab[1,2][l],c)!=obs(tab[1,3][l],c) for c in A)
        for k in corners:
            for sign in (-1,1):
                t=tab[k][l].copy()
                delta=scale(sign*coef/100)
                for c in A:
                    t[c,index[T1,c]]+=delta
                    t[c,index[T4,c]]-=delta
                norm(t)
                assert prepare(t)==prepared[k][l]
    x1=obs(tab[1,1][172],2)
    x4=obs(tab[1,4][172],2)
    x1.subtract(x4)
    assert {y:Q(z,D)for y,z in x1.items() if z}=={index[T1,2]:Q(1,35),index[T4,2]:Q(-1,35)}
    print('PASS sharp q transfer e4 to e1, last input 2 on 172, all four labels keep q motion')
    actual={(l,s,c):Q(x,D) for s,row in enumerate(tr[1]) for (c,l),x in row.items() if l in H}
    assert actual=={(172,33,0):Q(35,82),(177,26,0):Q(35,82),(173,34,0):Q(15,23),(178,27,0):Q(15,23)}
# Check the sampling law by counting outputs of every subset, then take
# coordinatewise minima over actual output histograms. Both steps are
# independent of the formula for the skip mass in the supplied report.
@lru_cache(None)
def target(past):
    rr=[]
    for c in A:
        full=(*past,c)
        rr.append(Counter(Y.index(tuple(sorted(h))) for h in combinations(full,5)))
    skip=common(rr)
    prob={(-1,y):t for y,t in skip.items()}
    for c,r in enumerate(rr):
        for y,z in r.items():
            d=z-skip.get(y,0)
            if d:
                assert (c,y) in inverse
                prob[c,y]=d
    return prob,math.comb(len(past)+1,5),prepare(prob)
def compare(row,past,unit):
    expected,n,m=target(tuple(sorted(past)))
    assert row.keys()==expected.keys()
    assert all(n*v==unit*expected[z] for z,v in row.items())
    return Q(m,n)
def cost(w,b,p,q):
    # Scaled by 336 as in width.tex, Section 1.
    z=w.count(0)
    if len(set(w))==5:
        r=next(c for c in A if w.count(c)==2)
        if r==0:return Q(68,3)if b==0 else Q(4)
        return Q(32 if w[-1] in (0,r)else 16,3)if b==r else Q()
    if len(set(w))==4 and z>=2:
        i,=set(I)-set(w)
        return Q(z,3)*(4*(p==i)+(8+(q==i)if b==0 else Q(7,2)if b==i else 4))
    return Q()
pre0,pre1=([prepare(r)for r in rows] for rows in laws[:2])
seen1=set();seen2=set()
weights=Counter(); peaks=Counter(); n=0
# For all directions of the eight affine coordinates, check the change
# after the entire history. Use differences from one of the corners.
dirs=[(i,1) for i in I[1:]]+[(1,i) for i in I[1:]]
changes=[]
for k in dirs:
    changes.append([{y:v-tab[1,1][l][y]for y,v in row.items() if v!=tab[1,1][l][y]}
                    for l,row in enumerate(tab[k])])
patterns=Counter()
for idx,y in enumerate(Y):
    mult=120//math.prod(math.factorial(y.count(c))for c in A)
    assert compare(laws[0][idx],y,D)==Q(pre0[idx],D)
    for t in A:
        w=(*y,t)
        mu=obs(tr[0][idx],t)
        seen1.update(mu)
        early=compare(mix(mu,laws[1]),w,D**2)
        assert Q(sum(val*pre1[l]for l,val in mu.items()),D**2)==early
        pattern=tuple(672*(Q(mu[s],82*D)-Q(mu[s+1],92*D))for s in (44,33,26,20))
        patterns[pattern]+=1
        assert len(set(pattern))==1
        for b in A:
            nu=obs(mix(mu,tr[1]),b)
            seen2.update(nu)
            assert sum(nu.values())==D**2
            assert sum(nu[l]*coef for l,coef in H.items())==0
            opt=compare(mix(nu,tab[1,1]),(*w,b),D**3)
            assert all(not any(mix(nu,mat).values()) for mat in changes)
            for k,prep in prepared.items():
                deficit=opt-Q(sum(v*prep[l] for l,v in nu.items()),D**3)
                assert 336*deficit==cost(w,b,*k)
                weights[k]+=deficit*mult
                peaks[k]=max(peaks[k],deficit)
            n+=1
assert n==3150 and seen1==set(range(179))and seen2==set(range(187))
assert set(peaks.values())=={Q(17,252)} and set(weights.values())=={Q(48*5**7,15625)}
assert patterns==Counter({(0,)*4:625,(1,)*4:5})
print('PASS histories',n,'x 16 profile corners, all stops and exact laws, mean 48/15625, peak 17/252')
if d==Q(69,4):print('PASS 625 zero patterns and 5 unit patterns, exact four-label drift cancellation at all 3150 histories')
if d==Q(69,4):print('Analytic extension h(q) = min(1/100,(B-1/35)q1) for B >= 1/27')
