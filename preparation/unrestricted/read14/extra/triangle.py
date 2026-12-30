"""Independent checks for the triangle and product-price arguments using P's original exposed face as input.
Run from this directory with python3 -IBS triangle.py.
No assertions about individual attainability of any remaining coordinate.
"""
import json, os, runpy, sys
from pathlib import Path
from itertools import permutations, combinations, combinations_with_replacement
from fractions import Fraction as Q
from collections import Counter, defaultdict
from hashlib import sha256
if not __debug__: raise SystemExit('enable assertions')
base=Path(__file__).resolve().parents[3]
print('Environment',sys.platform,__import__('platform').machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
for s in ('unrestricted/common/common.tex','exact/data/machine179.json','constrained/face_check.py','constrained/mean-face.json'):
    if (base/s).is_file():print(s,sha256((base/s).read_bytes()).hexdigest())
A=tuple(range(5)); I=A[1:]; K=dict(zip(I,(44,33,26,20)))
U={i:tuple(c for c in A if c!=i) for i in I}
Y=list(combinations_with_replacement(A,5))
M={i:(k,-1) for i,k in K.items()}
N={i:(k,0) for i,k in K.items()}
R={i:(k+1,1+i%4) for i,k in K.items()}
P={i:(k+1,0) for i,k in K.items()}
G={i:(k+1,i) for i,k in K.items()}
H={i:(k+1,-1) for i,k in K.items()}
def v(i,j):return (0,0,*(t for t in I if t not in (i,j)))
def trip(j):return (0,0,0,j)
V={v(i,j) for i,j in combinations(I,2)}
T={trip(j) for j in I}
alpha,beta=Q(123,112),Q(69,56)
# Independent direct check of full seventh skip law through intersections
doc=json.loads((base/'exact/data/machine179.json').read_bytes())
mu={}
for w,row in zip(Y,doc['layers'][0],strict=True):
    for c in A:
        z=Counter()
        for d in (row['next_skip'],row['next_read'][c]):
            for x,t in d.items():z[int(x)]+=Q(t)
        assert sum(z.values())==1 and min(z.values())>0
        mu[w+(c,)]=z
support7={s:set(Y) for s in range(179)}
for w,d in mu.items():
    # Minimum histogram masses over all possible seventh letters
    joint=[Counter(tuple(sorted(y)) for y in combinations(w+(b,),5)) for b in A]
    common=set.intersection(*(set(r) for r in joint))
    for s in d:support7[s]&=common
    if w==(0,1,2,3,4,0):skip7={y:Q(min(r[y] for r in joint),21) for y in common}
mass=mu[(0,1,2,3,4,0)]
for i in I:
    y=(0,*U[i])
    assert skip7[y]==Q(1,21) and support7[K[i]]=={y}
    assert [s for s in mass if y in support7[s]]==[K[i]]
    assert 56*skip7[y]/mass[K[i]]==Q(896,41)
    assert alpha*(56-56*skip7[y]/mass[K[i]])==Q(75,2)
print('PASS seventh skip, K and N masses from full stopping laws')
# Original coordinates of mean-optimal profiles, no assumption of symmetric solutions
src=runpy.run_path(str(base/'constrained/face_check.py'))
lp,cost,allow=src['exposed'](True)
eqs=[]
for row,(l,u) in zip(lp.rows,lp.bounds,strict=True):
    if l==u:eqs.append({k:v for k,v in row.items() if k in allow}|({-1:-l} if l else {}))
B=src['Basis']();assert len(eqs)==57799 and B.fill(eqs,ignore=(-1,))==9024
one={-1:1}
def add(*terms):
    z=Counter()
    for a,r in terms:
        for t,x in r.items():
            if t==-1 or t in allow:z[t]+=a*x
    return {k:x for k,x in z.items() if x}
def eq(*terms):assert not B.reduce(add(*terms)),(terms,B.reduce(add(*terms)))
def price(i,b):
    rows=[add((best,one),(-1,prep)) for (w,a),(best,prep,n) in cost.items()
          if b==a and tuple(sorted(w))==(0,0,*U[i])]
    assert rows
    for z in rows[1:]:eq((1,z),(-1,rows[0]))
    return rows[0]
p={i:add((Q(1,4),price(i,1+i%4)),(-1,one)) for i in I}
q={i:add((1,price(i,0)),(-1,price(i,1+i%4)),(-4,one)) for i in I}
assert src['Basis']().fill([B.reduce(r) for r in (*p.values(),*q.values())])==7
F={};supports=defaultdict(set)
for u in allow:
    key=lp.var[u]
    if len(key)!=4:continue
    s,b,c,y=key
    if c<0:continue
    t=list(Y[y]);t.remove(c);t=tuple(t)
    r=(s,b)
    F[r,c,t]={u:1}
    if B.reduce({u:1}):supports[r,c].add(t)
def f(r,c,t):return F.get((r,c,t),{})
def total(r,c):return add(*[(1,f(r,c,t))for t in supports[r,c]])
def all_F(r):return set().union(*(supports[r,c] for c in A))
branches={(s,b) for s in range(179) for b in range(-1,5)}
assert {r for r in branches if T&all_F(r)}==set(N.values())|set(P.values())
assert {r for r in branches if V&all_F(r) and r[1] in (-1,0)}==set(M.values())|set(N.values())
for i in I:
    assert not all_F(H[i]) and all_F(P[i])<={U[i]}|T
    assert supports[N[i],i]==supports[R[i],i]=={U[i]}
    eq((beta,f(G[i],i,U[i])),(-Q(3,2),one))
    for c in A:
        eq((beta,total(R[i],c)),(-2,one))
        for j in I:
            if j==i:continue
            Rj=(K[i]+1,j)
            for t in supports[Rj,c]|supports[R[i],c]:eq((1,f(Rj,c,t)),(-1,f(R[i],c,t)))
print('PASS all 1074 branches, V at seventh zero and T globally. All R variants coincide in F.')
for i,j in permutations(I,2):
    for c in I:
        eq((alpha,f(N[i],c,trip(j))),(int(c!=i),q[j]),(int(c==j),q[i]),(-int(c!=i),one))
    assert {t for t in I if v(i,j) in supports[M[t],j]}=={j}
    assert {t for t in I if v(i,j) in supports[G[t],j]}=={i}
    assert U[j] not in supports[G[i],j]
    for k in set(I)-{i,j}:assert v(j,k) not in supports[G[i],j]
for rows in ((M,R),(N,P)):
    for r,s in combinations([row[i] for row in rows for i in I],2):
        assert any(not (supports[r,c]&supports[s,c]) for c in A)
print('PASS paired restrictions, diagonal and off-diagonal 000j identities, 28+28 separations')
def x(i,j):return add((alpha/2,f(M[i],i,v(i,j))))
def y(i,j,c):return add((beta/2,f(R[i],c,v(i,j))))
for i in I:
    eq(*[(1,x(i,j))for j in I if i!=j],(-1,one),(-2,p[i]))
    for c in I:eq(*[(1,y(i,j,c))for j in I if i!=j],(-int(i!=c),one))
    for j in set(I)-{i}:
        eq((1,x(i,j)),(-1,x(j,i)))
        eq((1,x(i,j)),(-1,y(i,j,j)))
        for c in I:
            eq((1,y(i,j,c)),(1,y(j,i,c)),(-1,x(i,j)))
            eq((2,y(j,i,c)),(-alpha,f(M[i],c,v(i,j))))
            eq((2,y(i,j,c)),(-alpha,f(N[i],c,v(i,j))))
            eq((2,y(i,j,c)),(-beta,f(G[i],c,v(i,j))))
print('PASS edge degrees, oriented masses and links, each ordered edge and all four roots')
# The individual seventh-skip equations used in W, previously checked directly.
idx={key:i for i,key in enumerate(lp.var) if i in allow}
def var(key):return {idx[key]:1} if key in idx else {}
def prep(r,t):return var((*r,-2,t))
def skip(r,y):return var((*r,-1,Y.index(y)))
newrows=[add((1,var(('k',K[i]))),(-Q(896,41),one)) for i in I]
print('Augmented rank',B.fill(newrows,ignore=(-1,)))
Z={i:(K[i]+2,0) for i in I}
gamma=Q(45,112)
for i in I:
    assert not all_F(Z[i]) and not B.reduce(skip(Z[i],A))
    assert not all_F(H[i]) and not B.reduce(skip(H[i],A))
    assert {y0 for y0 in Y if B.reduce(skip(H[i],y0))}=={(0,*U[i])}
    assert {t for t in combinations_with_replacement(A,4) if B.reduce(prep(H[i],t))}=={U[i]}|{v(i,j)for j in I if i!=j}
    for j in I:
        if j==i:continue
        t=v(i,j)
        eq((alpha,prep(N[i],t)),(alpha,prep(N[j],t)),(2,x(i,j)),(gamma,prep(Z[i],t)),(gamma,prep(Z[j],t)),(-9,one))
        # P_i^* and N_i must have q-carriers
        eq((beta,f(P[i],i,trip(j))),(1,q[j]),(-1,one))
        # All supports at h_a omit words v+j, for j,k different from a
        for a in I:
            if a in (i,j):continue
            word=tuple(sorted((*t,i)))
            assert a in word and j not in word
            eq((1,skip(H[a],word)))
            eq((1,prep(H[a],t)))
    eq(*[(alpha,prep(M[i],v(i,j))) for j in I if i!=j],(4,p[i]),(-13,one))
print('PASS all six auxiliary edge identities, pure supports, omitted words, P-star witnesses and M row sums')
K0=set(K.values())
K1={k+1 for k in K0}
hist=[r for r in mu.values() if not set(r)&K0]
assert len(hist)==561 and set().union(*(set(r) for r in hist))==set(range(179))-(K0|K1)
for i in I:
    r=mu[(0,0,*U[i])]
    assert set(r)&(K0|K1)=={K[i],K[i]+1}
    assert 672*r[K[i]]==123 and 672*r[K[i]+1]==138
print('PASS 561 histories avoiding K states cover precisely the 171 others, four 000xyz histories isolate each pair')
