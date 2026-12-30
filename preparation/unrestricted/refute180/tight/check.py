"""Finite ingredients for the hard-branch bound. Rebuilds the unsymmetrised system
through ../audit.py, with the two original JSONs as data. No additional packages."""
from pathlib import Path
import runpy
globals().update(runpy.run_path(str(Path(__file__).resolve().parents[1]/'audit.py')))
def y(i,j):return w(i,*U[j])
def L(i,k):return 132+2*i,k
banned={(y(i,j),w(i,i,k,k,l)) for i,j,k,l in permutations(I)}
good={z for z,(s,p) in rows.items() if not any(x in s and y0 in s for x,y0 in banned)}
covered={(s,t) for b,z,mu in groups if z in good and {(s,t) for s,m in mu for t in (b,-1) if (s,t) in by}<=pure for s,m in mu for t in (b,-1) if (s,t) in by}
a0=set(covered)
FMN={(K[j]+u,i)for i,j in permutations(I,2) for u in (3,4,5)}
FMN|={(t,-1) for i in I for t in NT[i]}
FMN|={(MT[i][j]+u,-1) for i,j in permutations(I,2) for u in (0,1)}
covered|=FMN|{(K[j]+u,i)for i,j in permutations(I,2) for u in (0,2)}
covered|={ab for ab in pure if by[ab]<={(-2,u) for u in U.values()}}
print('groups',len(good),rankmod(rows[z][0] for z in good),'covered',len(covered),'graph branches',len(a0),'uncovered FMN',FMN-a0)
assert len(good)==275 and rankmod(rows[z][0] for z in good)==125
assert len(covered)==846 and covered<=pure
for i,j,k,l in permutations(I):
    assert not any((-1,y(i,j)) in by[ab] and (-1,w(i,i,k,k,l)) in by[ab] for ab in covered)
    p=L(i,k)
    assert p in off and not any(delta(p,v) for v in D)
    eq((1,S(p,y(i,j))),(-2,one))
    assert not P(p,a(i,l))
    allowed={(-1,y(i,j)),(-2,U[j]),(-2,a(i,k)),(-2,n(i,j))}
    for ab in covered:
        if (-1,y(i,j)) in by[ab]:
            assert sp(p)&by[ab]<=allowed,(p,ab,sp(p)&by[ab])
    assert rankmod(rows[z][0] for z in good if q[j] not in rows[z][0] or w(0,0,i,i,k) not in rows[z][0])==125
    for ab in covered-a0:
        if (-1,q[j]) in by[ab] and (-1,w(0,0,i,i,k)) in by[ab]:assert ab==(K[j],i)
    assert all(not S(ab,q[j]) or not S(ab,w(0,0,i,i,k)) for ab in FMN)
print('PASS hard intersections, 24 demands, restricted graph ranks, FMN and mixed q supports')
for j in I:
    for ab in covered:
        if not S(ab,q[j]): continue
        assert {k for k in I if S(ab,q[k])}=={j}
        assert coord(ab,-2)&D<=star[j]
    for i in set(I)-{j}:
        part={v for v in X30-D if delta((K[j],i),v)}
        assert part=={n(i,j)}|{a(i,x)for x in set(I)-{i,j}}
print('PASS q-star supports on all 846 branches, individual K_j,i only touch block i')
unif={(75,-1),(22,4)}
base2=base|{L(i,k)for i,k in permutations(I,2)}
for i,j in permutations(I,2):
    forbidden=unif|{H,*map(B,I)}|{E[k] for k in I if k!=i}|{DD[k] for k in I if k!=i}
    forbidden|={L(k,l)for k,l in permutations(I,2)if i not in (k,l)}
    assert all(not S(ab,y(i,j)) for ab in forbidden)
for i,k in permutations(I,2):
    # Three rows sum (in projection) to 2U + 4 S. The other side is spanned
    # by two uniform branches, neither of which has any S_(i U_j).
    combos=[(3,L(i,k)),(3,DD[i]),(2,E[k])]
    eq(*((t,S(ab,A)) for t,ab in combos),(-12,one))
    for c in A:
        for j in A:
            eq(*((t,F(ab,c,U[j]))for t,ab in combos),(-6*int(c!=j),one))
assert len(base2)==22 and base2<=off
assert all(not any(delta(ab,v) for v in D) for ab in base2)
print('PASS 12 projected identities L_ik + D_i + (2/3)E_k = 2U + 4S, disjoint supports')
# Enumerate the finite cases used in the proof. m is the number of labels
# on the restricted pure branches. k is the number of rank-four local spaces.
for active in powerset(I):
    if len(active)<3:continue
    for extra in powerset(I):
        if len(active)==3 and extra: continue
        def arc(i,j):return i!=j and (i in extra or j not in extra)
        assert any(all(arc(d0,j) for j in set(I)-{d0}) and arc(a0,b0) and arc(b0,a0)
                   for d0,a0,b0 in permutations(active,3))
for k0 in range(5):
    least=999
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
                extra=(k0+1)//2+int(k0%2==0 and z0==0)
                bound=num+29+z0+extra
                assert bound>=182,(k0,num,h,z0,bound)
                least=min(least,bound)
    print('k',k0,'least guaranteed inclusive count',least)
print('PASS finite premises for 182. Dimension and support arguments are in REPORT.md.')
