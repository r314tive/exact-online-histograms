"""Exact check of a common 12-mover law and short-edge decompositions.
No optimizer. Needs this certificate, the input machine and the mean-face dual."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from math import lcm
import runpy,sys,hashlib,json
if not __debug__:raise SystemExit('enable assertions')
wd=Path(__file__).resolve().parent
src=wd.parents[1]
env=runpy.run_path(str(src/'refute180/audit.py'))
for k in 'M N Pstar Qb R I A V U F eq one total combine reduce coord names groups law K Y'.split():globals()[k]=env[k]
a,b=Q(123,112),Q(69,56)
def certload(name):
    data=(wd/name).read_bytes()
    print(name,hashlib.sha256(data).hexdigest())
    return json.loads(data,object_pairs_hook=env['pairs'])
short='--slim' in sys.argv
qcorner=4 if short and '--q4' in sys.argv else 1
slimfile='slim-root1-q4.json' if qcorner==4 else 'slim-root1.json'
if '--separated' in sys.argv:
    short=True
    slimfile='separated-q1.json'
z=certload(slimfile if short else 'certificate1-1_4.json')
doc=json.loads((src.parent/'exact/data/machine179.json').read_bytes())
rows=defaultdict(Counter)
for key,t in z.items():
    u=names[int(key)];v=Q(t)
    assert v>0
    if len(u)==4:
        s,h,c,w=u
        rows[s,h][c,w]=v
    elif len(u)==1:
        assert v==56*sum(map(Q,doc['layers'][1][u[0]]['skip'].values()))
    else:assert v==Q(68,3)
assert len(rows)==1049
def add(out,row,k):
    for pos,x in row.items():
        val=out[pos]+k*x
        if val:out[pos]=val
        else:out.pop(pos,None)
def scaled(row,k):
    return Counter({pos:x*k for pos,x in row.items() if x*k})
def difference(u,v):
    ans=u.copy()
    add(ans,v,-1)
    return ans
def mass(row):
    assert min(row.values(),default=1)>0,row
    tot={sum(v for (c,w),v in row.items() if c<0 or c==d) for d in A}
    assert len(tot)==1,(tot,row)
    return tot.pop()
def maximal(row):
    assert not any(all(row[c,w] for c in A) for w in set(w for c,w in row if c>=0)),row
def common(q):
    supp=Counter(set().union(*(set(row) for row in q)))
    maximal(supp)
def project(row):
    ans=Counter()
    for (c,v),x in row.items():
        if c==-2:
            ans[-2,()]+=x
            for k in A:ans[k,v]+=x
        else:ans[c,v]+=x
    return ans
def middle():
    for s,t in enumerate(doc['layers'][1]):
        sk=56*sum(map(Q,t['skip'].values()))
        assert mass(rows.get((s,-1),Counter()))==sk
        for c in A:assert mass(rows.get((s,c),Counter()))==56-sk
middle()
for row in rows.values():maximal(row)
print('PASS 1049 branches, frozen middle decisions, all branch residuals maximal')
def desired(z,b,mu,p):
    w=list(z);w.remove(b)
    if len(set(w))==5:
        i=next(i for i in A if w.count(i)==2)
        if i==0:return Q(68,3) if b==0 else Q(4)
        if b!=i:return Q(0)
        vals=double[tuple(w),mu]
        assert len(vals)==1
        return next(iter(vals))
    if len(set(w))==4 and w.count(0)>=2:
        i=next(i for i in I if i not in w)
        return Q(w.count(0),3)*(4*p[i]+(8+int(i==qcorner) if b==0 else Q(7,2) if b==i else 4))
    return Q()
double=defaultdict(set)
for x,t in zip(Y,doc['layers'][0],strict=True):
    for c in A:
        raw=Counter()
        for d in [t['next_skip'],t['next_read'][c]]:
            for j,u in d.items():raw[int(j)]+=Q(u)*672
        mu=tuple(sorted((j,int(u))for j,u in raw.items()))
        w=tuple(sorted((*x,c)))
        if len(set(w))==5:
            i=next(i for i in A if w.count(i)==2)
            double[w,mu].add(Q(32 if c in (0,i) else 16,3))
sc=lcm(*(x.denominator for r in rows.values() for x in r.values()))
bar={i:Q(1,4) for i in I}
def point(r):
    return {i:Q(int(r==i)) for i in I}
def projected_int(q):
    d=project(q)
    assert all((x*sc).denominator==1 for x in d.values())
    return Counter({k:int(v*sc) for k,v in d.items()})
def verify_rows(rows0,p):
    proj={ab:projected_int(r)for ab,r in rows0.items()}
    cost=Q()
    for (k,z,mu),n in groups.items():
        acc=Counter()
        for s,t in mu:
            for c in (-1,k):
                if (s,c) in proj:add(acc,proj[s,c],t)
        prep=acc.pop((-2,()),0)
        reads,best=law(z)
        assert acc==scaled(reads,672*sc)
        loss=6*(best-Q(prep,672*sc))
        assert loss==desired(z,k,mu,p),(z,k,loss,desired(z,k,mu,p))
        cost+=n*loss
    assert cost/(336*5**7)==Q(48,15625)
verify_rows(rows,bar)
print('PASS original joint laws and full profile at center p, q=e',qcorner)
E=list(combinations(I,2))
def tree_y(tree):
    near={i:{j for j in I if i!=j and tuple(sorted((i,j))) in tree} for i in I}
    y=Counter()
    for root in I:
        seen={root}
        while len(seen)<4:
            space=[(i,j)for j in seen for i in near[j]-seen]
            if not space:return None
            i,j=space[0];y[i,j,root]=Q(1)
            seen.add(i)
    for i,j in permutations(I,2):y[i,j,0]=sum((y[i,j,k] for k in I),Q())/4
    return +y
trees={edges:t for edges in combinations(E,3) if (t:=tree_y(edges))}
assert len(trees)==16
def mean(weights):
    d=Counter()
    for tree,w in weights.items():add(d,trees[tree],w)
    return d
center=mean({e:Q(1,16) for e in trees})
def degree(y,i):
    return sum(y[i,j,j] for j in I if i!=j)
def dyn(y,i):
    ma,ar=Counter(),Counter()
    for j in I:
        if j==i:continue
        w=V(i,j)
        x=y[i,j,j]
        ar[-2,w]=Q(3,2)-2*y[i,j,0]
        ma[-2,w]=Q(3,2)-2*y[j,i,0]
        for c in A:
            assert y[i,j,c]+y[j,i,c]==x
            ar[c,w]=2*y[i,j,1 if short and not c else c]
            ma[c,w]=2*y[j,i,1 if short and not c else c]
    for c in I:ma[c,U[i]]=2*int(c!=i)
    ma[0,U[i]]=Q(2*int(i!=1)) if short else Q(3,2)
    ar[i,U[i]]=Q(2)
    ar[0,U[i]]=Q(2*int(i==1)) if short else Q(1,2)
    assert min(ma.values())>=0 and min(ar.values())>=0 and mass(+ma)==6 and mass(+ar)==5
    return +ma,+ar
def repeated(i):
    return [(N[i],a),*(( (K[i]+1,k),b)for k in I if k!=i)]
affected={*M.values(),*N.values(),*((K[i]+1,k) for i in I for k in I)}
assert len(affected)==24
def build(y):
    d={}
    for i in I:
        ma,ar=dyn(y,i);mb,ab=dyn(center,i)
        assert mass(difference(scaled(rows[M[i]],a),mb))>=0
        for br,z0 in repeated(i):assert mass(difference(scaled(rows[br],z0),ab))>=0
        first=rows[M[i]].copy()
        add(first,difference(ma,mb),1/a)
        d[M[i]]=first
        for br,z0 in [*repeated(i),(Qb[i],b)]:
            v=rows[br].copy()
            add(v,difference(ar,ab),1/z0)
            d[br]=v
    assert set(d)==affected
    for ab,row in d.items():assert mass(row)==mass(rows[ab]);maximal(row)
    return d
td={tree:build(y) for tree,y in trees.items()}
for t,d in td.items():
    p={i:(degree(trees[t],i)-1)/2 for i in I}
    assert min(p.values())>=0 and sum(p.values())==1
    verify_rows(rows|d,p)
for ab in affected:common([d[ab] for d in td.values()])
print('PASS 16 oriented spanning trees, constant residuals, unchanged masses, joint laws, profiles, branchwise common minimizers')
# Every p is a mixture of the four stars. A change at q is handled separately by relabeling and convex combination.
for i in I:
    eq((b,total(Qb[i],0)),(-Q(15,2),one))
    eq((b,total(R[i],0)),(-2,one))
    eq((b,F(Qb[i],i,U[i])),(-Q(3,2),one))
    for j in set(I)-{i}:
        v=V(i,j)
        eq((a,F(M[i],i,v)),(-b,F(Qb[i],j,v)))
        eq((a,F(M[i],i,v)),(-b,F(R[i],j,v)))
        assert {k for k in I if v in coord(Qb[k],j)}=={i}
        assert {k for k in I if v in coord(M[k],j)}=={j}
        assert coord(Qb[i],j)&coord(M[j],j)=={v}
print('PASS for all optimal solutions: fixed Q and R free masses, Q cap, unique M/Q edge intersections')
# All real parameters: check finite premises for the affine transfer and oriented laws.
for i,j in permutations(I,2):
    v=V(i,j)
    for c in A:
        x=F(M[i],i,v)
        w=F(R[i],c,v)
        eq((b,w),(b,F(R[j],c,v)),(-a,x))
        eq((b,w),(a,F(M[i],c,v)),(-a,x))
        eq((b,w),(-b,F(Qb[i],c,v)))
        eq((b,w),(-a,F(N[i],c,v)))
        if c:
            eq((b,total(R[i],c,{V(i,k)for k in I if k!=i})),(-2*int(c!=i),one))
for i in I:
    assert coord(R[i],i)=={U[i]}
    for j in I:
        if j==i:continue
        assert U[i] not in coord(Qb[j],i)
        assert not coord(M[i],i)&coord(M[j],i)
        assert U[i] not in coord(R[j],i)
    for j in I:assert U[i] not in coord(M[j],i)
print('PASS orientation identities for all optimal solutions and M/R/Q separation')
# Only N, R, Q, M move. The change of M_i cancels the opposite change of
# N_i, R_i or Q_i at a prefix missing i, and at a full prefix all M sum to zero.
for (c,z0,mu) in groups:
    w0=list(z0);w0.remove(c)
    mu0=dict(mu)
    ma={i:Q(mu0.get(K[i],0),112) for i in I}
    ra={i:Q(mu0.get(K[i]+1,0),112) for i in I}
    if not any(ma.values()) and not any(ra.values()):continue
    if len(set(w0))==5:
        assert set(ma.values())=={Q(41,56)} and not any(ra.values())
        continue
    (i,)=set(I)-set(w0)
    assert w0.count(0) in (2,3) and len(set(w0))==4
    assert {t for t in I if ma[t] or ra[t]}=={i}
    assert ma[i]/a==ra[i]/b==Q(w0.count(0),3)
print('PASS all prefix weights for arbitrary oriented transfers')
# Uniform tree-center constants dominate the R-compatible part of Q and
# the whole A on N,R. Uniqueness of minimizers is not needed for a new
# family: the exact mean forces optimal preparation whenever attained.
if not short:
    for i in I:
        _,core=dyn(center,i)
        rem=difference(scaled(rows[Qb[i]],b),core)
        for c in (0,i):rem[c,U[i]]+=Q(1,2)
        assert min(rem.values())>=0
        assert min((x for (c,v),x in rem.items() if c==-2),default=1)>=0
        assert rem[i,U[i]]==rem[0,U[i]]==0
    print('PASS Q contains A except the half U_i at inputs 0,i, residual nonnegative')
# The state permutation used to transport q=e1 to other q vertices also
# preserves each skip/read decision at step seven.
cols=env['columns']
sign={frozenset(v):j for j,v in enumerate(cols)}
middle_sk=[sum(map(Q,t['skip'].values())) for t in doc['layers'][1]]
for perm in permutations(I):
    pi=(0,*perm)
    st=[sign[frozenset((tuple(sorted(pi[c] for c in w)),pi[k],v) for w,k,v in col)] for col in cols]
    assert all(middle_sk[j]==middle_sk[s] for j,s in enumerate(st))
    assert all(st[K[i]+u]==K[pi[i]]+u for i in I for u in (0,1))
print('PASS all 24 relabelings preserve middle decisions and equivariant dynamic rows')
if short:
    old=runpy.run_path(str(wd.parent/'direct.py'))
    solved={}
    for ab,row in rows.items():
        if ab in M.values() or ab in N.values() or ab in Qb.values() or ab in Pstar.values():continue
        residual=row.copy()
        for i in I:
            if ab in [(K[i]+1,k) for k in I if k!=i]:
                add(residual,dyn(center,i)[1],-1/b)
        solved[ab]=old['resolve'](residual)
        assert mass(residual)==sum(solved[ab].values())
    assert len(solved)==1033
    for i in I:
        Arow=dyn(center,i)[1]
        Nr=difference(scaled(rows[N[i]],a),Arow)
        assert mass(Nr)>0
        for tree,t in td.items():
            Ar=dyn(trees[tree],i)[1]
            assert mass(Ar)==5
            assert Nr+Ar==scaled(t[N[i]],a)
            for k in set(I)-{i}:
                ab=(K[i]+1,k)
                assert old['mix'](old['fixed'],solved[ab])+scaled(Ar,1/b)==t[ab]
    print('PASS 171 old + N residual, P, M, Q, A per i, 191 labels, 12 movers across all p, q=e',qcorner)
