"""Finite prerequisites for REPORT.md.

Run with assertions. All input variables are the original, unsymmetrised
ones. No primal witness or optimiser is an input.
"""
from pathlib import Path
from itertools import permutations, product, combinations
from fractions import Fraction as Q
import runpy
if not __debug__:
    raise SystemExit('enable assertions')
here = Path(__file__).resolve().parent
proof = runpy.run_path(str(here.parents[1] / 'joint_lower.py'))
for name in ('I A K B H E DD M N Pstar Qb R F S P sp L q y a n w U D by pure off star coord '
             'delta combine eq one good X30 rows rankmod FMN covered groups g0 V d '
             'footprint touch allpure').split():
    globals()[name]=proof[name]
base=proof['env']
for name in ('C powerset diagonals r base2').split():
    globals()[name]=base[name]
assert len(allpure)==854

# Any non-pure contribution of a marked SP-coordinate on E_i produces
# a column positive on every pair with second index i. The same SP tags
# can only occur at one of the endpoints on all 22 selected branches.
unif={(75,-1),(22,4)}
for i in I:
    assert all(sp(ab)=={(-1,A)} for ab in unif)
    forbidden=unif|{E[j]for j in I if i!=j}|{DD[j]for j in I if i!=j}
    forbidden|={L(j,k)for j,k in permutations(I,2)if i not in (j,k)}
    for ab in forbidden:
        assert not sp(E[i])&sp(ab), (i,ab,sp(E[i])&sp(ab))
    assert not S(E[i],A)
    for v in X30-D:
        eq((112,delta(E[i],v)),*((-1,C[i,j].get(v,{})) for j in I if i!=j))
    assert not touch(E[i])
print('PASS E markers on all 22 branches, 96 E-to-C identities')

# The 251 aggregate equations all lie in the kernel of the extra edge
# projection. For one edge this also holds if a singleton is discarded.
assert all(any(touch(ab)<=star[j]for j in I)for ab in allpure)
assert all(not touch(ab)for ab in FMN)
assert not footprint(H)-D
assert all(not footprint(B(i))-D for i in I)
for i,j in permutations(I,2):
    assert not touch((K[j]+2,i))
    assert touch((K[j],i))<=star[j] and (K[j],i) in allpure
    assert (K[j]+2,i) in allpure
sel=set()
for z in good:
    sy,py=rows[z]
    v=set(py)&X30
    if len(v&D)<=1 or v<=D:
        sel.add(z)
        assert any(v&D<=star[j]for j in I)
assert len(sel)==251 and rankmod(rows[z][0]for z in sel)==125
supporting=set()
for b,z,mu in g0:
    if z not in sel:continue
    for s,weight in mu:
        for t in (b,-1):
            ab=s,t
            if ab not in by:continue
            supporting.add(ab)
            assert ab in allpure
            assert footprint(ab)<=set(rows[z][1])
assert len(supporting)==726
for i,j,k,l in permutations(I):
    for pair in ({q[j],w(0,0,i,i,k)},{w(0,0,i,i,k),w(0,0,i,i,l)}):
        assert all(not pair<=set(rows[z][0])for z in sel)
        assert all(not pair<=coord(ab,-1) for ab in FMN)
        assert all(not pair<=coord(ab,-1) for ab in supporting)
        for t in set(I)-{i,j}:
            assert not pair<=coord((K[j],t),-1)
        assert all(not pair<=coord(B(t),-1)for t in I)
print('PASS 251 histograms, 726 branches, rank 125 mod 101, no paired skips, all edge-star supports')

# The four-index obstruction needs no correction involving (K_i+1,*).
def Ralt(i,l):return K[i]+1,l
def kdev(i):return combine((1,{K[i]:1}),(-Q(896,41),one))
def gap(i,l,j):
    b=Ralt(i,l)
    z=d(l,j)
    skip=w(0,0,l,l,j)
    assert {q[i],skip}=={v for v in coord(b,-1)if any(v[:k]+v[k+1:]==z for k in range(5))}
    x=combine((1,delta(b,z)),(1,S(b,q[i])))
    assert x==combine((3,P(b,z)),(-2,S(b,skip)))
    return x
for i,l,j,k in permutations(I):
    b=Ralt(i,l)
    for c in A:
        assert coord(b,c)==coord(R[i],c)
        for t in coord(b,c):eq((1,F(b,c,t)),(-1,F(R[i],c,t)))
    assert coord(b,i)=={U[i]} and diagonals(b)=={i} and A not in coord(b,-1)
    assert U[0]not in coord(b,0) and touch(b)<=star[i]
    eq((1,F(b,i,U[i])),(-r,one))
    skip=w(0,0,l,l,j)
    for ab in {*M.values(),*N.values(),*Pstar.values(),*Qb.values(),H,*(B(u)for u in I),*base2}:
        assert skip not in coord(ab,-1)
    for u,v in permutations(I,2):
        if v!=l:assert skip not in coord(Ralt(u,v),-1)
    terms=[]
    for a0,b0 in [(i,l),(l,i)]:
        for u,v in [(j,k),(k,j)]:
            terms.extend([(123,P(B(b0),d(i,l))),(92,gap(a0,b0,u)),
                (138,S(Ralt(b0,a0),q[b0])),(138,P(Qb[b0],d(j,k))),
                (138,P(Qb[b0],U[b0])),(336,one),
                (-82,delta((K[v],a0),d(a0,u))),(328,delta((K[v],a0),d(b0,u)))])
            assert (K[v],a0) in allpure
            assert {d(a0,u),d(b0,u)}<star[v]
    terms += [(-246,kdev(j)),(-246,kdev(k))]
    eq(*terms)
print('PASS 24 pair identities and alternative exceptional counts, all separation supports')

# The final h=4 argument uses only these finite combinatorial filters.
edges=list(combinations(I,2))
patterns=set()
for singles in powerset(edges):
    if len(singles)>4:continue
    def axis(i,j):return tuple(sorted((i,j)))in singles
    for vec in product(range(5-len(singles)),repeat=4):
        if sum(vec)+len(singles)!=4:continue
        sizes=dict(zip(I,vec))
        if any(sizes[i]>sum(not axis(i,j)for j in set(I)-{i})for i in I):continue
        if any(not any(axis(i,j)or sizes[j]for j in set(I)-{i})for i in I):continue
        for part in powerset(I):
            if not 1<=len(part)<=3:continue
            if not all(sizes[i]for i in part):continue
            if any(not axis(i,j)for i,j in combinations(set(I)-part,2)):continue
            norm={i for i in part if sizes[i]==1 and any(not axis(i,j)for j in set(I)-part)}
            if any(not axis(i,j)for i,j in combinations(norm,2)):continue
            pattern=min((tuple(sorted(tuple(sorted((perm[i-1],perm[j-1])))for i,j in singles)),
                  tuple(sizes[perm.index(i)+1]for i in I),tuple(sorted(perm[i-1]for i in part)))
                  for perm in permutations(I))
            patterns.add(pattern)
assert patterns=={(((1,2),),(0,0,1,2),(3,4)),(((1,2),(3,4)),(0,0,1,1),(3,4))}
print('PASS two patterns in the h=4 case:',sorted(patterns))

# Enumerate all remaining integer cases, using only the preceding 182 theorem
# as stated in refute180/tight/REPORT.md, including the two h=3 exclusions.
cases=set()
for k0 in range(5):
    for num in range(148,154):
        for h in range(7):
            if num<146+4-k0+h:continue
            for z0 in range(7):
                if h+z0<3:continue
                if k0 and h<2:continue
                if k0 and h==2 and z0<2:continue
                if k0==4 and h==2 and z0<3:continue
                if k0==4 and num==149 and h==3 and z0<=1:continue
                if k0==3 and num==150 and h==3 and z0==0:continue
                external=(k0+1)//2+int(k0%2==0 and z0==0)
                bound=num+29+z0+external
                if bound>182:continue
                assert bound==182
                cases.add((k0,num,h,z0,num-146-h-(4-k0)))
assert len(cases)==17
for k0,num,h,z0,surplus in sorted(cases):
    label=None
    if h<=1: label='small'
    if h==2 and z0<=2: label='small'
    if h==2 and z0==3:
        assert k0==4 and not surplus
        label='two axes'
    if z0==0 and not surplus:
        assert h<6 and (k0!=2 or h==3)
        label='zero extra'
    if h==3 and z0==1 and not surplus:
        assert k0>=2
        label='three stars'
    if h==3 and surplus:
        assert surplus==1 and (k0==3 and z0==0 or k0==4 and z0<=1)
        label='split rank four or three stars'
    if h==3 and z0==2:
        assert not surplus and k0==4
        label='two extra'
    if h==4 and z0==1:
        assert not surplus and k0==4
        label='four directions'
    assert label is not None
    print('k m h z surplus',k0,num,h,z0,surplus,label)
print('PASS all 17 integer boundary cases classified. Analytic arguments in REPORT.md.')

# Independent short derivation. Use only (1),(2), the new marker bound and
# the elementary initial exclusions of sections 2 and 3. No old h=3 tests.
survivors={}
for k0,h,z0,f in product(range(5),range(7),range(8),range(5)):
    if f>4-k0:continue
    marks=(k0+f+int(f>0)+1)//2
    for num in range(146+4-k0+h,154):
        if num+z0+max(marks,(k0+1)//2+int(k0%2==0 and z0==0))>153:continue
        if k0 and h<2:continue
        if h==0:
            assert z0==0 or f<4
            continue
        if z0==0 and h<3:continue
        if z0==1 and h<=2:
            assert f<4 and (h==1 or k0>0 or f==0)
            continue
        if z0==2 and h<=2:
            assert f==0 and (h==1 or k0>0)
            continue
        sigma=num-146-(4-k0)-h
        x=(k0,num,h,z0,sigma)
        survivors[x]=max(survivors.get(x,0),f)
assert len(survivors)==15
assert set(survivors)-cases=={(3,150,3,0,0),(4,149,3,0,0),(4,149,3,1,0)}
assert {x for x,v in survivors.items() if v}=={(2,151,3,0,0),(3,150,3,0,0)}
for x,v in sorted(survivors.items()):
    assert v<=1
    print('independent (k,m,h,z,sigma), max missing E',x,v)
print('PASS independent 15 cases after section 3, using neither the 182 theorem nor its edge-case lemmas')

# Explicit counterexample for the isolated system (3) at h=0, z=3.
for i in I:
    partner={1:2,2:1,3:4,4:3}[i]
    other=set(I)-{i,partner}
    directed={j:({V(i,partner):1} if j==partner else {V(*other):-1} if j==min(other) else {}) for j in I if j!=i}
    s0={j:int(j in other)for j in I if j!=i}
    assert sum(s0.values())==2
    for j,g in directed.items():
        assert set(g)<=star[j] and g.get(V(i,j),0)==1-s0[j]
    for e0 in D:
        assert sum(g.get(e0,0)for g in directed.values())==1-sum(s0[j] for j in s0 if e0 in star[j])
        assert 3*3-sum(3 for j in I if e0 in star[j])==3
print('PASS isolated counterexample h=0 z=3 for (3)')

# Profile increment. Reuse the same unreduced variables, not a second LP.
# Here the middle-law integer weight is 672*mu and responses are in units 1/56.
for i in I:
    prefix=w(0,0,*U[i])
    for b in set(I)-{i}:
        z=w(*prefix,b)
        hits=[mu for cb,cz,mu in groups if cb==b and cz==z]
        assert hits
        for mu in hits:
            terms=[(6*base['law'](z)[1]-2,one)]
            terms.extend((-Q(weight,112),P((s,t),v)) for s,weight in mu for t in (b,-1)
                         for c,v in by.get((s,t),()) if c==-2)
            terms.extend((-Q(246,224),F(M[i],i,V(i,j))) for j in I if j!=i)
            eq(*terms)
profiles=set()
for graph in powerset(edges):
    nbr={i:{j for j in I if i!=j and tuple(sorted((i,j))) in graph} for i in I}
    if len(graph)<3 or not all(nbr.values()):continue
    for deferred in powerset(I):
        if len(deferred)>3:continue
        count=16+(4-len(deferred))+sum(len(v&deferred)-int(v<=deferred)for v in nbr.values())
        assert count>=19
        if count==19:
            assert len(graph)==3
            profiles.add(tuple(sorted(Q(len(v)-1,2) for v in nbr.values())))
assert profiles=={(0,0,0,1),(0,0,Q(1,2),Q(1,2))}
print('PASS profile increment, 12 degree premises and exceptional equality profiles')
