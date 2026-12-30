"""Independent finite checks for the fixed-transition lower bounds.
Run from reviewstatic with python3 -IBS static-facts.py.
Uses the earlier face checker, problem builder and exact row reduction.
No new support checker, solver or primal witness is used.
"""
from pathlib import Path
from itertools import permutations, combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from fractions import Fraction as Q
import sys, runpy, os, platform
from hashlib import sha256
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parents[2]
print('Native runtime',sys.version,platform.platform(),platform.machine(),'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
for p in ['exact/data/machine179.json','constrained/mean-face.json','unrestricted/width.tex','unrestricted/variation/responses.tex','unrestricted/terminal-exact/terminal.tex','unrestricted/common/common.tex']:
    print(sha256((root/p).read_bytes()).hexdigest(),p)
face=runpy.run_path(str(root/'constrained'/'face_check.py'))
lp,cost,allow=face['exposed'](True)
basis=face['Basis']()
unit={-1:Q(1)}
def lin(*terms):
    out=Counter()
    for a,vec in terms:
        for i,v in vec.items():out[i]+=a*v
    return {i:v for i,v in out.items() if v}
def eq(*terms):
    rr=basis.reduce(lin(*terms))
    assert not rr,rr
def row(r):
    return {i:x for i,x in r.items() if i in allow}
constraints=[lin((1,row(r)),(-lo,unit)) for r,(lo,hi) in zip(lp.rows,lp.bounds,strict=True) if lo==hi]
assert len(constraints)==57799 and basis.fill(constraints,ignore=(-1,))==9024
print('PASS   original equations',len(constraints),'rank',len(basis.by))
del constraints
A=tuple(range(5));I=A[1:];notin=lambda *rest:set(I)-set(rest)
K=dict(zip(I,(44,33,26,20)))
W=dict(zip(I,(153,113,110,108)))
def word(*letters):return tuple(sorted(letters))
U={i:word(*(set(A)-{i})) for i in A}
V=lambda i,j:word(0,0,*notin(i,j))
Y=list(combinations_with_replacement(A,5)); X=list(combinations_with_replacement(A,4))
h=lambda i:(K[i]+1,-1)
M=lambda i:(K[i],-1)
R=lambda i,j:(K[i]+1,j)
Qb=lambda i:R(i,i)
sub=lambda i,j:word(i,*U[j])
skip=lambda i:sub(0,i)
col={lp.var[k]:k for k in allow if basis.reduce({k:1})}
sp=defaultdict(set)
for key in col:
    if len(key)!=4:continue
    s,b,c,u=key
    if c!=-2:
        t=list(Y[u])
        if c>=0:t.remove(c)
        u=tuple(t)
    sp[s,b].add((c,u))
def cell(key):return {col[key]:1} if key in col else {}
S=lambda z,y:cell((*z,-1,Y.index(y)))
P=lambda z,v:cell((*z,-2,v))
F=lambda z,c,v:cell((*z,c,Y.index(word(c,*v))))
mass=lambda j:cell(('k',j))
pure={ab for ab,rr in sp.items() if not any(c>=0 or c==-1 and v==A for c,v in rr)}
assert len(sp)==1049 and len(pure)==926
def p_for(i):
    w=word(0,0,0,*notin(i))
    seq=[lin((Q(n,4)-1,unit),(-Q(1,4),row(r))) for (m,j),(n,r,_) in cost.items() if word(*m)==w and j in notin(i)]
    assert seq
    for v in seq:eq((1,v),(-1,seq[0]))
    return seq[0]
p={i:p_for(i) for i in I}
eq((-1,unit),*((1,v) for v in p.values()))
# Actual seventh stop, independently check the only contributor on 012340.
env=runpy.run_path(str(root/'constrained'/'problem.py'))
doc=env['src']['simple']('machine179')
allowed={}
for w,mu in env['src']['first'](doc):
    z=word(*w)
    ss=set.intersection(*(set(combinations(word(*z,c),5)) for c in A))
    for k,t in mu.items():
        if t:allowed[k]=allowed.get(k,ss)&ss
    if tuple(w)==(*A,0):testmu=mu
for i in I:
    assert allowed[K[i]]=={skip(i)}
    assert [s for s,t in testmu.items() if t and skip(i) in allowed[s]]==[K[i]]
    assert min(Counter(combinations(word(*A,0,c),5))[skip(i)] for c in A)==1
    assert 56/(21*testmu[K[i]])==Q(896,41)
print('PASS   actual seventh skip, all four forced branch masses')
# Direct elimination including k at the four s_i. This avoids separately
# summing the x graph or optimizing its edge weights.
for i in I:
    others=notin(i)
    assert h(i) in pure
    assert sp[h(i)]=={(-1,skip(i)),(-2,U[i])}|{(-2,V(i,j))for j in others}
    eq((1,mass(K[i]+1)),(-Q(280,23),unit),(1,S(Qb(i),skip(i))),(1,P(Qb(i),U[i])),
       *((-1,P(h(i),V(i,j))) for j in others))
    # Sum down a column, at an arbitrary parameter p, not just at a vertex.
    eq(*((1,P(ab,V(j,i))) for j in others for ab in [h(j),Qb(j)]),
       (-Q(41,46),mass(K[i])),(Q(41,46)*(Q(336,41)+Q(224,123)),unit),
       (Q(224,69),p[i]))
    for j in others:
        parts=notin(i,j)
        t=(K[i]+2,j)
        eq((46,P(Qb(i),U[i])),(-46,S(R(i,j),sub(j,i))),(-46,P(R(i,j),U[i])),(-Q(224,3),unit),
           *((-5,P((W[i],j),word(0,j,j,x))) for x in parts),
           *((15,P(t,word(0,j,j,x))) for x in parts))
        assert t in pure
        assert sp[t]=={(-1,sub(j,i)),(-2,U[i])}|{(-2,word(0,j,j,x)) for x in parts}
        for z in [(K[i],j),t]:
            vv=word(j,j,*parts)
            assert not P(z,vv)
            assert {y for c,y in sp[z] if c==-1 and vv in set(combinations(y,4))}=={sub(j,i)}
        for k,r in permutations(I,2):
            assert bool(S((K[k],r),sub(j,i)))==((k,r)==(i,j))
eq(*((1,mass(K[i]+1)) for i in I),*((-Q(41,46),mass(K[i])) for i in I))
assert Q(896,46)==Q(448,23)
assert Q(41,46)*(Q(896-336,41)-Q(3*224,123))==Q(168,23)==Q(448-280,23)
assert Q(46,15)*Q(112,69)==Q(224,45)
print('PASS   4 exact column sums, 4 pure row sums, total k, 12 paid preparations and mixed skip exclusions')
E0=set(combinations(I,2))
edge={V(i,j):{i,j} for i,j in E0}
xy=lambda i,j:word(0,0,i,j)
def B(i):return (K[i],i)
H=75,0
def projected(ab,t):
    return lin((3,P(ab,t)),*((-1-t.count(c),S(ab,word(*t,c))) for c in A))
def contacts(t):
    c,w=t
    if c==-2:return {w}&edge.keys()
    if c==-1:return set(combinations(w,4))&edge.keys()
    return set()
def nonempty(ab):return {t for t in sp[ab] if contacts(t)}
def hit(tags):return set().union(*(contacts(t) for t in tags))
def centers(hits):return set(I).intersection(*(edge[e] for e in hits))
def submasks(tags):
    for k in range(1,len(tags)+1):
        for g in combinations(sorted(tags),k):yield set(g)
def ids(i,t):
    if t==0:return {1:(133,170),2:(135,174),3:(137,176),4:(139,177)}[i]
    b=[[0,65,62,60],[88,0,71,69],[92,79,0,73],[94,81,76,0]][i-1][t-1]
    return b,b+1
# Reconstruct the selected groups by direct enumeration of subhistograms.
groups=env['inputs'](doc)
hist={}
puregroups=Counter()
for b,z,mu in groups:
    touched={(s,c) for s,t in mu if t for c in [b,-1] if (s,c) in sp}
    if not touched<=pure:continue
    sy=Counter(combinations(z,5))
    if any(sub(i,j) in sy and word(i,i,k,k,l) in sy for i,j,k,l in permutations(I)):continue
    hist.setdefault(z,set()).update(touched)
    puregroups[z]+=1
covered=set().union(*hist.values())
assert len(hist)==275 and puregroups.total()==775 and len(covered)==790
old={z for z in hist if len(set(combinations(z,4))&edge.keys())<=1 or
     all(t in edge for t in combinations(z,4) if len(set(t))==3)}
assert len(old)==251
def rank(rows):
    piv={}
    for rr in rows:
        rem={x:Q(t) for x,t in rr.items() if t}
        while rem:
            j=min(rem)
            if j not in piv:
                piv[j]={k:t/rem[j] for k,t in rem.items()}
                break
            rem=lin((1,rem),(-rem[j],piv[j]))
    return len(piv)
assert rank(Counter(combinations(z,5)) for z in old)==125
for z in old:
    sy,py=Counter(combinations(z,5)),Counter(combinations(z,4))
    shared=set(py)&edge.keys()
    assert centers(shared)
    assert hit({(-1,y) for y in sy})==shared
    if len(shared)>=2:assert not any(word(0,0,i,i,j) in sy for i,j in permutations(I,2))
    for ab in hist[z]:
        assert hit(sp[ab])<=shared
    for v in edge:assert 3*py[v]==sum((v.count(c)+1)*sy[word(*v,c)] for c in A)
unitrows={ab for ab in pure if sp[ab]<={(-2,v)for v in U.values()}}
assert len(unitrows)==20
tab=[]
for ab in sorted(unitrows):
    data={}
    for c,v in sp[ab]:
        parts=[k for k in (1,4) if not basis.reduce(lin((5,P(ab,v)),(-56*k,unit)))]
        assert len(parts)==1
        data[v]=parts[0]
    tab.append(data)
assert rank(tab)==5
sel=covered|unitrows|{(s,-1) for i in I for t in U[i]for s in ids(i,t)}
sel.update((K[j]+u,i)for i,j in permutations(I,2)for u in (0,2,3,4,5))
assert len(sel)==846
sel.update(z for z in pure if hit(sp[z]))
assert len(sel)==854 and sel<=pure
assert all(centers(hit(sp[z])) for z in sel)
for j in I:
    assert h(j) in sel
    for z in sel:
        if (-1,skip(j)) in sp[z]:assert centers(hit(sp[z]))=={j}
no_contact={(75,-1),(22,4)}|{(75,i) for i in I}|{(132+2*i,-1)for i in I}
no_contact|={(132+2*i,j)for i,j in permutations(I,2)}
no_contact|={(s,t)for i in I for t in U[i]for s in ids(i,t)}
assert len(no_contact)==54 and all(not hit(sp[z]) for z in no_contact)
print('PASS   reconstructed 854, 54 branches from the face, exact ranks 125+5, graph copy vanishes on 251 histograms')
# At H (resp. the B branches) check all 1023 (resp. 63) nonempty
# possible masks on skips and preparations contributing to shared edges.
qtag=lambda i:(-1,skip(i))
assert {t for t in sp[H] if t[0]<0}=={qtag(i)for i in I}|{(-2,t)for t in edge}
for i in I:eq((1,S(H,skip(i))),(-3,unit))
for t in edge:
    eq((1,P(H,t)),(-3,unit))
    eq((1,projected(H,t)),(-3,unit))
for g in submasks(nonempty(H)):
    hh=hit(g)
    if not centers(hh):continue
    if len(hh)==1: assert g=={(-2,next(iter(hh)))}
    else:
        j,=centers(hh)
        assert all(t==qtag(j) or t[0]==-2 and j in edge[t[1]] for t in g)
for i in I:
    assert nonempty(B(i))=={qtag(j)for j in notin(i)}|{(-2,xy(i,j))for j in notin(i)}
    for g in submasks(nonempty(B(i))):
        hh=hit(g)
        if len(hh)>1:assert i not in centers(hh)
        for j in notin(i):assert (V(i,j)in hh)==(qtag(j)in g)
    eq((1,mass(K[i])),(-Q(1568,41),unit),
       *((1,S(B(i),skip(j))) for j in notin(i)),
       *((1,P(B(i),xy(i,j))) for j in notin(i)))
    for t in edge:
        eq((41,projected(B(i),t)),(336,unit),*((41,projected((K[j],i),t))for j in notin(i)))
        eq((1,P(B(i),t)),*((1,P((K[j],i),t))for j in notin(i)),
            (-Q(336,41)*int(i not in edge[t]),unit))
    for j in notin(i):
        ab=K[j],i
        assert ab in sel
        assert nonempty(ab)=={qtag(j)}|{(-2,V(j,k)) for k in notin(i,j)}|{(-1,word(0,0,i,i,k))for k in notin(i,j)}
        assert projected(ab,V(i,j))==lin((-1,S(ab,skip(j))))
        assert projected(B(i),V(i,j))==lin((-1,S(B(i),skip(j))))
        eq((1,S(ab,skip(j))),(1,S(B(i),skip(j))),(-Q(336,41),unit))
for i,j,k,l in permutations(I):
    c=nonempty(B(i))&nonempty(B(j))
    assert c=={qtag(k),qtag(l),(-2,V(k,l))}
    assert c&nonempty(B(k))=={qtag(l)}
    assert not c&nonempty(B(k))&nonempty(B(l))
    for g in submasks(c):
        assert centers(hit(g)) or {qtag(k),qtag(l)}<=g
        assert V(i,j) not in hit(g)
        assert (V(i,k)in hit(g))==(V(j,k)in hit(g))==(qtag(k)in g)
print('PASS   H and B masks, fixed S and P, 24 projected G identities including all P variation parts')
# Pair identity, including all corrections before specialization.
for a,b,x,y in permutations(I):
    terms=[]
    for (r,t),(u,v) in product(((a,b),(b,a)),((x,y),(y,x))):
        z=R(r,t)
        bad=word(0,0,t,t,u)
        assert centers(hit(sp[z]))=={r}
        assert projected(z,V(r,v))==lin((3,P(z,xy(t,u))),(-2,S(z,bad)),(-1,S(z,skip(r))))
        assert all(not S(z0,bad) for z0 in no_contact|{H}|{B(i)for i in I})
        assert all(not S(z0,bad) for i in I for z0 in (M(i),(K[i],0),R(i,0),Qb(i)))
        assert all(not S(R(i,j),bad) for i,j in permutations(I,2) if j!=t)
        assert {w for c,w in sp[z] if c==r}=={U[r]}
        assert U[0] not in {w for c,w in sp[z]if c==0}
        for c in A:
            for tag in {w for d,w in sp[z]|sp[R(r,u)] if d==c}:
                eq((1,F(z,c,tag)),(-1,F(R(r,u),c,tag)))
        terms.extend([(123,P(B(t),xy(r,t))),(92,projected(z,V(r,v))),(92,S(z,skip(r))),
                      (138,S(R(t,r),skip(t))),(138,P(Qb(t),xy(u,v))),(138,P(Qb(t),U[t])),
                      (336,unit),(-82,projected((K[v],r),xy(r,u))),(328,projected((K[v],r),xy(t,u)))])
    for s in (x,y):terms.extend([(-246,mass(K[s])),(246*Q(896,41),unit)])
    eq(*terms)
print('PASS   all 24 ordered pair identities, corrections and disjoint supplier supports')
# The positive free part of an extra R label cannot coincide with a
# diagonal charge on an ordinary branch. Also audit the three sibling
# R branches on which the charge could instead be selected.
special={M(i)for i in I}|{(K[i],0)for i in I}|{R(i,t)for i in I for t in A}
ordinary=set(sp)-special-pure
diags={ab for ab in ordinary if any(F(ab,c,U[c])for c in A)}
assert len(ordinary)==95 and len(diags)==8 and not (no_contact|{H}|{B(i)for i in I})&diags
assert all({w for c,w in sp[ab]if c==0}=={U[0]} for ab in diags)
for i,j in permutations(I,2):
    assert {c for c in A if F(R(i,j),c,U[c])}=={i}
    eq((1,F(R(i,j),i,U[i])),(-Q(112,69),unit))
for i,j in permutations(I,2):
    for k in notin(i,j):
        bad=word(0,0,i,i,k)
        for t in notin(i,j):assert not S((K[j],t),bad)
print('PASS   eight ordinary diagonal branches and disjoint kappa sources')
