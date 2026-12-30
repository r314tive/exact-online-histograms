"""Independent checks for hidden-state lower bounds. No local modules imported."""
from pathlib import Path
from fractions import Fraction as Q
import runpy
from math import comb,prod
from itertools import combinations
from hashlib import sha256
if not __debug__: raise RuntimeError("Enable assertions")
from itertools import combinations_with_replacement as multicomb, permutations
from collections import Counter,defaultdict
H=Path(__file__).resolve().parents[2]
A=tuple(range(5));I=A[1:]
Y=list(multicomb(A,5)); X=list(multicomb(A,4))
U=[tuple(c for c in A if c!=j) for j in A]
K=dict(zip(I,(44,33,26,20)))
M=[[0]*5,[0,0,65,62,60],[0,88,0,71,69],[0,92,79,0,73],[0,94,81,76,0]]
N=dict(zip(I,((133,170),(135,174),(137,176),(139,177))))
for key in ('exact/data/machine179.json','constrained/mean-face.json'):
    print(key,sha256((H/key).read_bytes()).hexdigest())
face=runpy.run_path(str(H/'constrained'/'face_check.py'));Basis=face['Basis']
lp,cost,allow=face['exposed'](True)
del cost
def rk(rows): return Basis().fill(list(rows))
basis=Basis()
assert basis.fill([{k:x for k,x in row.items() if k in allow}|({-1:-l} if l else {})
      for row,(l,u) in zip(lp.rows,lp.bounds,strict=True) if l==u],ignore=(-1,))==9024
def old(c,t):
    if c==-2:return t
    y=list(Y[t])
    if c>=0:y.remove(c)
    return tuple(y)
possible=defaultdict(dict)
for k in allow:
    key=lp.var[k]
    if len(key)!=4 or not basis.reduce({k:1}):continue
    s,b,c,t=key
    pos=(c,old(c,t));assert pos not in possible[s,b]
    possible[s,b][pos]=k
def purecoord(key):return key[0]<0 and key!=(-1,A)
pure={ab for ab,rows in possible.items() if all(map(purecoord,rows))}
assert len(pure)==926 and len(possible)==1049
def add(*terms):
    out=Counter()
    for factor,vec in terms:
        for i,v in vec.items():out[i]+=factor*v
    return {i:v for i,v in out.items() if v}
def eq(*terms):
    out=basis.reduce(add(*terms))
    assert not out,out
ONE={-1:1}
def w(*xs):return tuple(sorted(xs))
def q(j):return w(0,*U[j])
def d(i,j):return w(0,0,i,j)
def dual(i,j):return d(*(set(I)-{i,j}))
def B(i):return (K[i],i)
def single(ab,c,t):
    v=possible[ab].get((c,t))
    return {v:1} if v is not None else {}
def delta(ab,v):
    return add((3,single(ab,-2,v)),*((-1-v.count(t),single(ab,-1,w(t,*v))) for t in A))
def gd(i,j,v):
    return add((-Q(41,336),delta((K[j],i),v)),(-Q(15,336),delta((K[j]+2,i),v)))
def sp(ab):return {(c,t) for c,t in possible[ab] if c<0}
def active(ab):
    return {key for key in possible[ab] if not purecoord(key)}
def reaches_d(ab):
    return any(c==-2 and t in coord or c==-1 and t in sup for c,t in sp(ab))
coord={d(i,j) for i,j in combinations(I,2)}
sup={w(*v,t) for v in coord for t in A}
assert len(coord)==6
star={j:{dual(i,j) for i in I if i!=j} for j in I}
assert {q(j) for j in I}<=sup
special={(K[i],b) for i in I for b in (-1,0)}|{(K[i]+1,b) for i in I for b in A}
ordinary=set(possible)-special-pure
off={ab for ab in ordinary if all(c==-1 or v in U and v!=U[c] for c,v in active(ab))}
assert len(ordinary)==95 and len(off)==87
H0=(75,0)
E={i:(75,i) for i in I}
D={i:(132+2*i,-1) for i in I}
base={(22,4),(75,-1),*E.values(),*D.values()}
assert base|{H0,*map(B,I)}<=off
assert not any(map(reaches_d,base))
assert sp(H0)=={(-1,q(j)) for j in I}|{(-2,v) for v in coord}
for c,v in sp(H0):eq((1,single(H0,c,v)),(-3,ONE))
for v in coord:eq((1,delta(H0,v)),(-3,ONE))
for i in I:
    assert sp(B(i))=={(-1,A)}|{(-1,q(j)) for j in I if j!=i}|{(-2,d(i,j)) for j in I if j!=i}
    for v in coord:
        eq((Q(41,336),delta(B(i),v)),(1,ONE),*((-1,gd(i,j,v)) for j in I if i!=j))
    for j in I:
        if j==i:continue
        ab=K[j],i
        assert ab in pure and (K[j]+2,i) in pure
        assert not reaches_d((K[j]+2,i))
        assert not single(ab,-2,dual(i,j))
        assert {t for c,t in sp(ab) if c==-1 and t in sup}=={q(j)}|{w(0,0,i,i,x) for x in I if x not in (i,j)}
        assert {t for c,t in sp(ab) if c==-2 and t in coord}==star[j]-{dual(i,j)}
        eq((1,gd(i,j,dual(i,j))),(-Q(41,336),single(ab,-1,q(j))))
        eq((1,gd(i,j,dual(i,j))),(Q(41,336),single(B(i),-1,q(j))),(-1,ONE))
    eq(*((1,gd(i,j,dual(i,j))) for j in I if j!=i),
       (Q(560,336),ONE),(-Q(41,336),{lp.var.index(('k',K[i])):1}),
       *((-Q(41,336),single(B(i),-2,d(i,j))) for j in I if j!=i))
print('PASS off witnesses, 24 identities scaled Delta(B_i) = sum G_ij - 1, caps and totals')
# Enumerate pure aggregates, and states with possible middle skip outputs.
def count(z,y):return prod(comb(z.count(c),y.count(c)) for c in A)
src=runpy.run_path(str(H/'exact'/'reached.py'))
doc=src['simple']('machine179')
used=set();Z=set();groups=set();middle={};p0=None
for word,mu in src['first'](doc):
    assert min(mu.values())>0 and sum(mu.values())==1
    if word==A+(0,):p0=mu
    can=set(combinations(tuple(sorted(word)),5))
    for s in mu:middle[s]=middle.get(s,can)&can
    for b in A:
        raw={(s,t) for s in mu for t in (b,-1)}&set(possible)
        if raw<=pure:
            used.update(raw)
            z=w(*word,b)
            Z.add(z)
            groups.add((z,b,tuple(sorted(mu.items()))))
assert Z=={z for z in multicomb(A,7) if len(set(z))<5}
assert len(groups)==911 and len(used)==890 and len(Z)==315
for i in I:
    assert middle[K[i]]=={q(i)} and {s for s in p0 if q(i) in middle[s]}=={K[i]}
    assert p0[K[i]]==Q(41,336) and count(A+(0,),q(i))==1 and Q(56,21)/p0[K[i]]==Q(896,41)
support={(s,-1) for i in I for s in N[i]}
for i,j in permutations(I,2):
    support|={(M[i][j],-1),(M[i][j]+1,-1)}
    support|={(K[j]+u,i) for u in (3,4,5)}
assert support<=used
# Outside these aggregates, pure branches involving S_(0U_j) are exactly
# (K_j,i), i!=j, and (K_j+1,*). The latter has only q(j) in the skip part.
for j in I:
    out={ab for ab in pure-used if (-1,q(j)) in sp(ab)}
    assert out=={(K[j]+1,-1)}|{(K[j],i) for i in I if i!=j}
    assert {v for c,v in sp((K[j]+1,-1)) if c==-1}=={q(j)}
    for ab in out:
        assert {v for c,v in sp(ab) if c==-1 and v in {q(l) for l in I}}=={q(j)}
        assert {v for c,v in sp(ab) if c==-2 and v in coord}<=star[j]
print('PASS 315 histograms, 911 groups, 890 branches, F/M/N coverage, remaining 36 supports and middle k')
graph={z:{y:count(z,y) for y in set(combinations(z,5))} for z in Z}
for z,row in graph.items():
    for v in set(combinations(z,4)):
        assert 3*count(z,v)==sum((1+v.count(t))*row.get(w(*v,t),0) for t in A)
assert rk(graph.values())==125
checked=0
for j in I:
    others={q(k) for k in I if k!=j}|{w(0,0,i,i,x) for i,x in permutations(I,2) if j not in (i,x)}|(coord-star[j])
    assert len(others)==12
    for y in others:
        sub=[r for z,r in graph.items() if q(j) not in r or not count(z,y)]
        assert rk(sub)==125,(j,y)
        checked+=1
print('PASS rule excluding two simultaneous coordinates for independent pure labels:',checked,'subgraphs of rank 125')
urows=[]
for ab in pure:
    if all(c==-2 and v in U for c,v in sp(ab)):
        ru={}
        for c,v in sp(ab):
            ix=single(ab,c,v)
            vals=[x for x in (Q(56,5),Q(224,5)) if not basis.reduce(add((1,ix),(-x,ONE)))]
            assert len(vals)==1
            ru[v]=vals[0]
        urows.append(ru)
assert len(urows)==20 and rk(urows)==5
print('PASS 20 rows of rank 5 in P_U. Finite premises for the joint bound 180.')
