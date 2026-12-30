"""Cross-check the two full eliminations and audit the new 185 proof.
Run python3 -IBS verify185.py from this directory.
All exact arithmetic.  The real dimension argument is in terminal-exact/terminal.tex.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations, combinations, product
from collections import Counter
import runpy, hashlib, os
from functools import cache
if not __debug__:
    raise RuntimeError("Enable assertions")
here=Path(__file__).resolve().parent
root=here.parent
proved=root/'refute180/step185'
print('INPUT HASHES')
for name in ['blind185/verify185.py','width.tex','blind184/verify.py',
             'terminal-exact/terminal.tex','refute180/step185/check185.py',
             'merge148/more/check183.py','joint_lower.py','refute180/tight/check.py','refute180/audit.py',
             '../constrained/mean-face.json','../exact/data/machine179.json']:
    print(hashlib.sha256((root/name).read_bytes()).hexdigest(),name)
print('--- Begin checked 185 script')
old=runpy.run_path(str(proved/'check185.py'))
print('--- End checked 185 script. Begin alternate elimination from blind184')
blind=runpy.run_path(str(root/'blind184/verify.py'))
print('--- End alternate elimination. New checks start here')
for key in '''A I J0 S P K U E B L H J1 J2 Dt y D X3 n a q pairs tuples star edge
    MT NT FMN base22 HB big support off tags sp cell sk ps var idx forced unit
    sumrows check footprint fixed agg sub prepared powerset'''.split():
    globals()[key]=blind[key]
# Reconcile different variable orders, alphabets and pivot conventions.
a0=old['proof']['base']
def string(t):return ''.join(map(str,t))
def br(s,t):return s,J0 if t==-1 else str(t)
def token(c):return {-1:S,-2:P}.get(c,str(c))
def canonical(t):
    if not t:return '','',''
    if len(t)==1:return t[0],'',''
    s,c,t0,v=t
    return br(s,c),token(t0),string(v)
translate={k:idx[canonical(t)] for k,t in enumerate(a0['names'])}
assert len(translate)==39177 and set(translate.values())==set(range(len(idx)))
assert {translate[k] for k,r in enumerate(a0['residual']) if r}==forced
translate[-1]=-1
assert len(a0['basis'])==len(blind['matrix'])==9024
for row in a0['basis'].values():
    check(*((z,var[translate[k]]) for k,z in row.items()))
# Inclusion and equal rank are enough, also test the reverse inclusion.
reverse={v:k for k,v in translate.items()}
for row in blind['matrix'].values():
    assert not a0['reduce']({reverse[k]:z for k,z in row.items()})
basis_difference=len({translate[k] for k in a0['basis']}-set(blind['matrix']))
assert basis_difference>0
assert {br(*r):{(token(t),string(w)) for t,w in supp} for r,supp in old['by'].items() if supp}==support
assert {br(*r) for r in old['allpure']}==big
assert {string(z)for z in old['sel']}==sub
print('PASS bidirectional span equality of both 9024-row bases,',basis_difference,
      'different pivots on each side, all 39177 names, 28318 forced zeros and 1049 supports')
print('PASS identical 854 branches and 251 graph supports')
@cache
def df(t,w):
    out=Counter()
    if t==P:out[w]=3
    if t==S:
        for i in range(len(w)):out[w[:i]+w[i+1:]]-=1
    return {v:z for v,z in out.items() if v in X3}
@cache
def contacts(r):
    return set().union(*(df(t,w) for t,w in sp(r)))
@cache
def form(r,v):
    return sumrows((df(t,w).get(v,0),cell(r,t,w)) for t,w in sp(r))
for r in support:
    assert contacts(r)==footprint(r)
def le(i,j,h):
    assert i in I and j!=h and {j,h}<=set(U[i])
    return ''.join(sorted(i+U[j].replace(h,'')))
def sig(i,p):return S,y(i,p)
def local(i):
    return {sig(i,p) for p in U[i]}|{(P,le(i,p,h)) for p,h in combinations(U[i],2)}
def pst(i,p):return {sig(i,p)}|{(P,le(i,p,h)) for h in U[i] if h!=p}
def zp(i,p):
    return tuple((r,p) for r in (NT[i] if p=='0' else [MT[i][p],MT[i][p]+1]))
def freecombo(rows):
    for (t,w) in {(S,A)}|set(product(A,U.values())):
        check(*((m,cell(r,t,w))for m,r in rows))
def mul(rows,t,w):return sumrows((m,cell(r,t,w))for m,r in rows)
def vec(rows,v):return sumrows((m,form(r,v))for m,r in rows)
Z={i:set().union(*(zp(i,p) for p in U[i])) for i in I}
reads=set.union(*Z.values())
extended=base22|reads
all59=extended|HB
assert (len(reads),len(extended),len(all59))==(32,54,59) and all59<=off
assert {br(*r) for r in old['reads']}==reads
assert all(not contacts(r)&D for r in extended)
assert all(not contacts(r)-D for r in HB)
assert set.union(*(set(v for t,v in local(i) if t==P)for i in I))==X3-D
caps=Counter()
for i in I:
    V=set(U[i])
    pp={w for t,w in local(i) if t==P}
    assert sp(E(i))==sp(Dt(i))==local(i)
    assert all(fixed(form(E(i),v))==3 for v in pp)
    assert all(contacts((K[j]+2,i))<=pp for j in I if j!=i)
    # Any subtype of a label must respect the same per-letter bans.
    for r in all59:
        if sp(r)&local(i):
            assert r in {E(i),Dt(i)}|Z[i]|{u for h in I if h!=i for u in (L(i,h),L(h,i))}
    for r in Z[i]|{E(i)}:
        assert contacts(r)<=pp
        for u in big:
            sup=sp(u)&sp(r)
            touch=sup&local(i)
            if not touch:continue
            caps['star']+=1
            assert any(touch<=pst(i,p) for p in V)
            assert all(not df(*x) for x in sup-local(i))
    for p in V:
        around={le(i,p,h) for h in V-{p}}
        assert df(*sig(i,p))==dict.fromkeys(around,-1)
        for t,w in pst(i,p)-{sig(i,p)}:assert df(t,w)=={w:3}
        r0,r1=zp(i,p)
        Zp=[(56,r0),(41,r1)]
        Mp=[(m,(r[0],J0)) for m,r in Zp]
        assert all(r in FMN&big and contacts(r)==around for m,r in Mp)
        assert not sk(r0,y(i,p))
        assert not any(ps(r0,w) for w in around)
        assert all(sp(r)<=local(i)|{(S,A),(P,U[p])} for m,r in Zp)
        freecombo(Zp+[(-Q(224,3),J2)])
        # A wrong free multiplier, sign or weight must be detectable.
        assert mul(Zp+[(-Q(223,3),J2)],S,A)
        assert mul([(-56,r0),(41,r1),(-Q(224,3),J2)],S,A)
        assert mul([(56,r0),(40,r1),(-Q(224,3),J2)],S,A)
        for w in X3:check((1,vec(Zp+Mp,w)))
        caps['Z']+=1
        sp0=mul(Zp,*sig(i,p))
        for h in V-{p}:
            w=le(i,p,h)
            check((1,mul(Zp,*sig(i,h))),(-336,unit))
            check((3,mul(Zp,P,w)),(-336,unit),(-1,sp0),(1,vec(Mp,w)))
            left=[(1,vec(Mp,v))for v in around-{w}]
            check(*left,(-168,unit),(-5,sp0),(-123,ps(r1,U[p])),(-123,ps((r1[0],h),w)))
            assert sumrows(left+[(-168,unit),(-4,sp0),(-123,ps(r1,U[p])),(-123,ps((r1[0],h),w))])
            caps['pair']+=1
        # Geometry of every triangle used in the shorter proof.
        for j,h,r in permutations(V-{p}):
            assert le(i,j,r) not in {v for t,v in pst(i,h)}
            if r=='0':assert le(i,j,r)==n(i,j)
            if '0' not in (j,h):
                t=L(i,h)
                assert fixed(sk(t,y(i,j)))==2
                for u in big:
                    sup=sp(u)&sp(t)
                    if sig(i,j) not in sup:continue
                    assert sup<={sig(i,j),(P,U[j]),(P,n(i,j)),(P,a(i,h))}
                    assert (P,le(i,j,h)) not in sup
                    assert all(not df(*x) for x in sup-local(i))
                    caps['L ordered triangle']+=1
assert (caps['star'],caps['Z'],caps['pair'])==(6120,16,48)
print('PASS four local stars over raw tag supports, all 30 coordinates of Z+M, pair budgets, perturbations',dict(caps))
for i,j in combinations(I,2):
    freecombo([(1,L(i,j)),(1,L(j,i)),(1,Dt(i)),(1,Dt(j)),(Q(2,3),E(i)),(Q(2,3),E(j)),
               (-Q(5,21),J1),(-Q(4,9),J2)])
    assert not (local(i)&local(j))
for i,j in pairs:
    assert {u for u in I if local(u)&sp(L(i,j))}=={i,j}
    # A label appearing on two different outgoing L edges for the
    # same block can only contribute marks with this first index.
    for h in set(I)-{i,j}:
        assert {u for u in I if local(u)&sp(L(i,j))&sp(L(i,h))}<={i}
print('PASS all six projected pair identities and all individual, private and shared marker restrictions')
# Check the separating-functional argument over sign patterns only.
# support d_i is positive if the marker is used on E or D. Every pair
# bearing a positive d_i must have both signs, hence all other markers
# are present. No leaf-leaf coefficient is then possible.
forced_stars=Counter()
for supp in powerset(I):
    for signs in product((-1,0,1),repeat=4):
        x=dict(zip(I,signs))
        centers={i for i in supp if x[i]}
        if not centers:continue
        if any(x[j]!=-x[i] for i in centers for j in I if i!=j):continue
        assert len(centers)==len(supp)==1 and all(signs)
        center=next(iter(centers))
        for i,j in combinations(set(I)-{center},2):
            assert x[i]==x[j]!=0
        forced_stars[center]+=1
assert forced_stars==dict.fromkeys(I,2)
print('PASS only the four signed K1,3 patterns and their negatives survive, no leaf pair admits a chosen marker')
# For each class of q labels, check the exact signed entry at the
# protected edge. This applies to arbitrary subsets of raw support.
for i,j in pairs:
    for r in [B(i),(K[j],i)]:
        assert {(t,w):df(t,w)[edge(i,j)] for t,w in sp(r) if edge(i,j)in df(t,w)}=={(S,q[j]):-1}
    assert contacts((K[j],i))&D<=star[j]
    assert not any(('s',''.join(sorted('00'+i+i+h)))in sp(r) for r in all59 for h in I if h!=i)
    for h in set(I)-{i,j}:
        assert not any(sk((K[j],h),''.join(sorted('00'+i+i+x))) for x in I if x!=i)
for r in big:assert any(contacts(r)&D<=star[j] for j in I)
for z in sub:
    sy,py=agg[z]
    ee=py.keys()&D
    assert any(ee<=star[j] for j in I)
    if len(ee)>=2:
        assert not py.keys()&(X3-D)
        assert all(not ('00'+''.join(sorted(i+i+x)))in sy for i,x in pairs)
    else:assert not sy.keys()&set(q.values())
print('PASS raw edge assignments and graph kernel on 251 histograms. R-forbidden skips absent on all 59 rows')
# Exhaust the discrete cases for z=0. The number of independent
# components beyond the axes is bounded below by the number of heads.
V=set(I)
edges={frozenset(e) for e in combinations(V,2)}
def edge2(i,j):return frozenset((i,j))
def clq(vs):return {frozenset(e) for e in combinations(vs,2)}
classes=Counter()
for R in powerset(I):
    b=len(R)
    for axes in powerset(edges):
        arrows={(i,j)for i,j in pairs if i not in R and edge2(i,j) not in axes}
        heads={j for i,j in arrows}
        for D0 in range(max(3,len(axes)+len(heads)),6-b):
            gap=D0-len(axes)-len(heads)
            # At most gap heads may lack a clean line due to rank,
            # and at most 5-b-D0 further ones due to kappa.
            if b<=1 and not (b==1 and axes==clq(V-R)):
                eligible={j for j in heads if sum(h==j for k,h in arrows)>=2}
                for misses in powerset(eligible):
                    if len(misses)>gap+5-b-D0:continue
                    assert any({(i,j),(i,k),(k,j),(j,k)}<=arrows and
                        {j,k}<=eligible-misses for i,j,k in permutations(V,3))
                classes['clean triangle']+=1
            elif b==1:
                assert axes==clq(V-R) and heads==R and D0==4
                classes['triangle of axes']+=1
            else:
                assert b==2 and axes==clq(V-R) and heads==R and D0==3
                classes['single axis']+=1
print('PASS z=0 discrete cases (R, axes, D0) under the dimension budget',dict(classes))
other=set()
for b,z,h,d in product(range(5),range(1,6),range(6),range(6)):
    if b+z+d>5 or h>d:continue
    if b==4:
        assert (z,d,h)==(1,0,0)
        continue
    if h<2:continue
    if z==1 or (z==2 and b==0):
        if h<3:continue
    other.add((b,z,h,d))
assert other=={(0,1,3,3),(0,1,3,4),(0,1,4,4),(0,2,3,3),(0,3,2,2),(1,1,3,3),(1,2,2,2)}
print('PASS z>0 cases (b,z,h,D)',sorted(other))
for sigs in product(range(3,7),repeat=4):
    b=sigs.count(3);c=sigs.count(4);q6=sigs.count(6)
    assert 130+5*b+sum(j for j in sigs if j>=4)+6+b+c+23==179+b+q6
print('PASS exact accounting of all 256 ordered dimensions, including the bonus for each full block')
print('PASS finite review. The real, nonnegative factorization proof is separate.')
# Extra premise for the conditional seventh projection. If E_i=(2/3)C_i
# under equality, the (0,j) coordinate of the scaled B_i exceeds that
# of E_j by 1/6 + 2 rho_j/3.
for i,j in pairs:
    u=U[j]
    Eij=cell(E(i),'0',u)
    Cij=sumrows([(Q(3,4),Eij),(Q(9,8),cell(Dt(i),'0',u))])
    assert fixed(Cij)==1 and not cell(E(j),'0',u)
    check((1,Eij),(Q(41,112),cell(B(i),'0',u)),(-Q(2,3),Cij),
          (-Q(1,6),unit),(-Q(2,3),blind['rho'][j]))
print('PASS all 12 coordinate identities for the conditional extra projection')
