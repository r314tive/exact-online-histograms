"""Independent static191 check. Reads only machine179 and static191 machine JSON and its axes.
No LP, helper or branch-level certificate imports. Run nice -n 15 python3 -IBS direct.py.
"""
from pathlib import Path
from itertools import product, combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
from math import lcm,comb,factorial,prod
import hashlib, json, os, platform, sys
if not __debug__: raise RuntimeError('Assertions required')
print(platform.platform(),sys.version.split()[0], 'nice', os.nice(0) if hasattr(os,'nice') else None)
base=Path(__file__).resolve().parents[1]
def distinct(pairs):
    assert len(pairs)==len(dict(pairs))
    return dict(pairs)
def load(p):
    data=p.read_bytes()
    print(p.name,hashlib.sha256(data).hexdigest())
    return json.loads(data,object_pairs_hook=distinct)
D=load(base.parent/'exact/data/machine179.json')['layers']
L=load(base/'static191/static191.json')['layers']
axes=load(base/'static191/static191-axes.json')
A=tuple(range(5));I=A[1:]
Y=list(combinations_with_replacement(A,5)); X=list(combinations_with_replacement(A,4))
U={i:tuple(t for t in A if t!=i) for i in A}
K=dict(zip(I,(45,34,27,21)))
M={i:(K[i]-1,-1) for i in I}; N={i:(K[i]-1,0) for i in I}
P={i:(K[i],0) for i in I}; B={i:(K[i],i) for i in I}
R={i:(K[i],i%4+1) for i in I}
def V(i,j):return (0,0,*sorted(set(I)-{i,j}))
m=Q(224,123);r=Q(112,69)
assert [len(u) for u in L]==[126,179,191] and D[0]==L[0]
def decode(row,mode=''):
    out=Counter()
    for c,rr in enumerate([row[mode+'skip'],*row[mode+'read']],-1):
        for t,x in rr.items():
            assert Q(x)>0
            out[c,int(t)]=Q(x)
    return out
def addto(d,r,t):
    for k,v in r.items():
        z=d.get(k,0)+v*t
        if z:d[k]=z
        else:d.pop(k,None)
def mix(rows,terms):
    out=Counter()
    for k,t in terms.items():addto(out,rows[k],t)
    return out
def mass(row):
    assert row and min(row.values())>0
    sizes={sum(x for (t,w),x in row.items() if t<0 or t==c) for c in A}
    assert len(sizes)==1
    return sizes.pop()
def basis(rows):
    # Sparse row elimination that retains exact coordinates for decomposition.
    piv={}
    def reduce_row(row):
        target=Counter(row);co=Counter()
        while target:
            k=min(target)
            if k not in piv: break
            v,exp=piv[k];a=target[k]
            addto(target,v,-a);addto(co,exp,a)
        return target,co
    for i,r0 in rows.items():
        v,co=reduce_row(r0)
        if not v: continue
        k=min(v);t=Q(1,v[k])
        u={j:t*x for j,x in v.items()}
        exp={j:-t*x for j,x in co.items()};exp[i]=t
        piv[k]=u,exp
    def solve(row):
        rest,co=reduce_row(row)
        assert not rest,rest
        assert min(co.values(),default=1)>=0,co
        return co
    return len(piv),solve
def old(c,t):
    y=list(Y[t])
    if c>=0:y.remove(c)
    return tuple(y)
def split(row):
    # Ensure output-given-label-and-c alone recovers skip and residual.
    skip=Counter({t:x for (c,t),x in row.items() if c<0})
    output=[skip+Counter({t:x for (k,t),x in row.items() if c==k}) for c in A]
    assert all(v.total()==1 for v in output)
    common=output[0].copy()
    for v in output[1:]:common &= v
    assert common==skip
    parts=Counter({(c,old(c,t)):a for (c,t),a in row.items() if a})
    for w in set(w for c,w in parts if c>=0):
        best=min(parts[c,w] for c in A)
        if best:
            for c in A:parts[c,w]-=best
            parts[-2,w]=best
    return +parts,output
routes={}
for s,t in enumerate(L[1]):
    assert decode(t)==decode(D[1][s])
    joint=decode(t,'next_')
    assert mass(joint)==1
    for c in (-1,*A):
        vec=Counter({j:x*56 for (u,j),x in joint.items() if c==u})
        assert vec.total()==sum(56*x for (u,j),x in decode(t).items() if c==u)
        if vec:routes[s,c]=vec
assert len(routes)==1049 and set().union(*(set(v) for v in routes.values()))==set(range(191))
center={i:decode(v) for i,v in enumerate(L[2])}
adjust={}
for mode,i,c,t,*s in axes:
    assert mode==1 and (c,t) in center[i] and len(s)==8 and (i,c,t) not in adjust
    vec=list(map(Q,s))
    assert sum(vec[:4])==sum(vec[4:])==0 and any(vec)
    adjust[i,c,t]=vec
assert len(adjust)==392
def vertex(h,z):
    out={i:r.copy() for i,r in center.items()}
    for (i,c,t),v in adjust.items():out[i][c,t]+=v[h-1]+v[z+3]
    assert all(min(a.values())>=0 for a in out.values())
    return {i:+v for i,v in out.items()}
def pure(row):return all(c<0 and w!=A for c,w in row)
def free(row):return Counter({(c,w):x for (c,w),x in row.items() if c>=0})
def maximal(row):
    return not any(all(row[c,w] for c in A) for w in {w for c,w in row if c>=0})
center_split={i:split(v)[0] for i,v in center.items()}
fixed={i:q for i,q in center_split.items() if i<171}
rank,solve=basis(fixed)
assert rank==170
bare={ab:mix(fixed,v) for ab,v in routes.items() if max(v)<171}
moving=set(routes)-set(bare)
assert moving=={*M.values(),*N.values(),*((K[i],b) for i in I for b in A)}
pure_rows={a:x for a,x in bare.items() if pure(x) and a not in {(K[i],-1) for i in I}}
assert len(pure_rows)==922 and basis(pure_rows)[0]==160
print('PASS rank 160 of 922 constant pure rows, rank 170 of 171 constant labels')
for k in (0,1):
    proj={a:Counter({(c,w):t for (c,w),t in row.items() if c>=0 or (c,w)==(-1,A)})
          for a,row in bare.items() if not pure(row) and any((j,U[j]) in row for j in A)==k}
    print('Ordinary diagonal flag',k,'count',len(proj),'rank in F and S_u',basis(proj)[0])
assert all(maximal(r0) for r0 in bare.values())
oc={}; split_map={}; branch_map={}
for h,z in product(I,repeat=2):
    vs=vertex(h,z)
    parsed={i:split(t) for i,t in vs.items() if i>=171}
    oc[h,z]={i:v for i,(u,v) in parsed.items()}
    labels=fixed|{i:u for i,(u,v) in parsed.items()}
    split_map[h,z]=labels
    rows={ab:mix(labels,routes[ab]) for ab in moving}
    assert all(maximal(q) for q in rows.values())
    branch_map[h,z]=rows
    for i in I:
        for j in set(I)-{i}:
            assert rows[M[i]][i,V(i,j)]==m*(h in (i,j))
    # For every positive old word the union of residual supports over vertices
    # must still miss an input. Checked below on labels and branches alike.
def check_union(arrays):
    for k in next(iter(arrays.values())):
        cells=set().union(*(set(rows[k]) for rows in arrays.values()))
        assert maximal(Counter(cells))
check_union(split_map);check_union(branch_map)
def changes(points):
    return {i for i in range(171,191) if len({tuple(tuple(sorted(c.items())) for c in oc[point][i]) for point in points})>1}
assert changes(list(oc))==set(range(171,191))
qq={172,173,177,178,182,183,187,188}
for z in I:assert changes([(h,z) for h in I])==set(range(171,191))
for h in I:assert changes([(h,z) for z in I])==qq
print('PASS conditional output only, 20 p-sensitive, 8 q-sensitive, common minimizers at labels and branches')
# The 171 constants have one linear dependency. It suffices to try
# an independent basis obtained by removing one of the last six.
solvers=[s for j in range(165,171)
         for rk,s in [basis({k:v for k,v in fixed.items() if k!=j})] if rk==170]
def resolve(row):
    for solver in solvers:
        try:
            a=solver(row)
        except AssertionError:continue
        assert mix(fixed,a)==row
        return a
    raise AssertionError(row)
def star(h,z):
    rows=branch_map[h,z]
    D=set(I)-{1} if h==1 else {h}
    J=set(I)-D
    pairs={(i,j) for i in D for j in J}
    assert len(pairs)==3
    L=dict(fixed)
    def take(name,row):
        scale=mass(row)
        assert maximal(row)
        L[name]=Counter({k:v/scale for k,v in row.items()})
    for i in I:
        for ab in [N[i],P[i],M[i] if i in D else B[i]]:take(ab,rows[ab])
        take(('R',i),free(rows[R[i]]))
    for i,j in pairs:
        if h==1:shared=Counter({(c,U[j] if c==i else V(i,j)):m for c in A})
        else:shared=free(rows[M[j]])
        assert mass(shared)==m
        take(('edge',i,j),shared)
    assert len(L)==190
    T={}
    for ab,row in rows.items():
        wt=Counter()
        if ab in L:wt[ab]=mass(row)
        elif ab in M.values():
            j=next(j for j in J if ab==M[j])
            for i in D:wt['edge',i,j]=m
        elif ab in B.values():
            i=next(i for i in D if ab==B[i])
            wt['R',i]=3*r/4
            for j in J:wt['edge',i,j]=r/4
        else:
            i=next(i for i in I if ab[0]==K[i])
            wt['R',i]=r
        left=row.copy()
        addto(left,mix(L,wt),-1)
        assert min(left.values(),default=1)>=0
        wt.update(resolve(left))
        assert wt.total()==mass(row) and mix(L,wt)==row
        T[ab]=wt
    return L,T
for h in I:
    allq={z:star(h,z) for z in I}
    assert all(t==allq[1][1] for l,t in allq.values())
    check_union({z:l for z,(l,t) in allq.items()})
    movers={key for key in allq[1][0] if any(l[key]!=allq[1][0][key] for l,t in allq.values())}
    assert movers==set(N.values())|set(P.values())
    print('PASS p=e%d, 190 labels directly from the JSON, 8 movers and q-independent routes'%h)
# Check the sampling and cost conditions from the position subsets.
from itertools import combinations
from functools import cache
def projected(a):
    t=Counter(a)
    for (c,v),x in a.items():
        if c==-2:
            del t[c,v]
            t[-2,()]+=x
            for b in A:t[b,v]+=x
    return t
def scaled(a,n):
    out={k:int(n*x) for k,x in a.items()}
    assert all(out[k]==x*n for k,x in a.items())
    return out
@cache
def law(v):
    skip=Counter(combinations(v,5));old=Counter(combinations(v,4))
    phi=min(old[U[i]] for i in A)
    if phi:skip[A]+=phi
    target={(-1,y):x*sc*672 for y,x in skip.items()}
    for c in A:
        for w,x in old.items():
            n=x-phi*(w==U[c])
            if n:target[c,w]=n*sc*672
    return target,35-5*phi
def loss(w,b,h,z):
    if len(set(w))==5:
        i=next(i for i in A if w.count(i)==2)
        if i==0:return Q(68,3) if b==0 else Q(4)
        if b!=i:return Q(0)
        return Q(32 if w[-1] in (0,i) else 16,3)
    if len(set(w))==4 and w.count(0)>=2:
        i=next(i for i in I if i not in w)
        return Q(w.count(0),3)*(4*(h==i)+(8+(z==i) if b==0 else Q(7,2) if b==i else 4))
    return Q(0)
pp={k:{a:projected(r) for a,r in t.items()} for k,t in branch_map.items()}
base_rows={a:projected(r) for a,r in bare.items()}|pp[1,1]
sc=lcm(*(x.denominator for t in (base_rows,*pp.values()) for r0 in t.values() for x in r0.values()))
fixed_proj={a:scaled(row,sc) for a,row in base_rows.items()}
diff={}
for pt,rows in pp.items():
    d={}
    for ab,row in rows.items():
        delta=Counter(scaled(row,sc))
        addto(delta,fixed_proj[ab],-1)
        if delta:d[ab]=delta
    diff[pt]=d
cost=Counter();peak=Counter();n=0;seen=set()
for k,x in enumerate(Y):
    wt=factorial(5)//prod(factorial(x.count(i)) for i in A)
    initial=decode(L[0][k],'next_')
    for a in A:
        w=(*x,a)
        mu=Counter()
        for (c,t),r0 in initial.items():
            if c in (-1,a):
                val=r0*672
                assert val==int(val)
                mu[t]+=int(val)
        assert mu.total()==672
        seen.update(mu)
        for b in A:
            n+=1
            base_row=Counter()
            active={}
            for s,t in mu.items():
                for j in (-1,b):
                    ab=s,j
                    if ab in fixed_proj:addto(base_row,fixed_proj[ab],t)
                    if ab in moving:active[ab]=t
            paid=base_row.pop((-2,()),0)
            target,oracle=law(tuple(sorted((*w,b))))
            assert base_row==target
            for pt,d in diff.items():
                change=Counter()
                for ab,t in active.items():
                    if ab in d:addto(change,d[ab],t)
                prep=paid+change.pop((-2,()),0)
                assert not change
                observed=6*(oracle-Q(prep,sc*672))
                assert observed==loss(w,b,*pt)
                cost[pt]+=wt*observed
                peak[pt]=max(peak[pt],observed)
assert seen==set(range(179)) and n==3150
assert all(cost[pt]/(336*5**7)==Q(48,15625) and peak[pt]/336==Q(17,252) for pt in pp)
print('PASS 16 x 3150 exact histories, 179 reachable middle states, profile, mean 48/15625, peak 17/252')
