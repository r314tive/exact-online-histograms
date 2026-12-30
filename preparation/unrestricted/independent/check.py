"""Blind replay from the original LP generator. No imports from unrestricted/.
Run nice -n 15 python3 -IBS unrestricted/independent/check.py
"""
from itertools import combinations as choose, combinations_with_replacement as multicomb, permutations as perms
from fractions import Fraction as Q
from math import gcd,lcm,comb,prod
from pathlib import Path
from collections import Counter,defaultdict
from hashlib import sha256
import json,sys,runpy,platform
if not __debug__: raise SystemExit('enable assertions')
top=Path(__file__).resolve().parents[2]
print(sys.version,platform.platform())
for p in ('unrestricted/width.tex','constrained/mean-face.json','exact/data/machine179.json'):
    print(p,sha256((top/p).read_bytes()).hexdigest())
A=tuple(range(5));I=A[1:];J=set(I)
def w(*x):return tuple(sorted(x))
Y=list(multicomb(A,5)); X=[x for x in multicomb(A,4) if len(set(x))==3]
def U(j):return tuple(k for k in A if k!=j)
def q(j):return w(0,*U(j))
def d(i,j):return w(0,0,i,j)
def cross(i,j):return d(*(J-{i,j}))
def n(i,j):return w(i,i,*(J-{i,j}))
def a(i,t):return w(0,i,i,t)
def y(i,j):return w(i,*U(j))
def C(z,v):return prod(comb(z.count(c),v.count(c)) for c in A)
D={d(i,j) for i,j in choose(I,2)}
s=dict(zip(I,(44,33,26,20)))
def B(i):return (s[i],i)
def L(i,t):return (132+2*i,t)
def E(i):return (75,i)
def DD(i):return (132+2*i,-1)
def R(i,l):return (s[i]+1,l)
H=(75,0);J1=(22,4);J2=(75,-1)
def add(*pairs):
    out={}
    for t,row in pairs:
        for i,v in row.items():
            z=out.get(i,0)+t*v
            if z:out[i]=z
            else:out.pop(i,None)
    return out
def normal(row):
    d=lcm(*(x.denominator for x in row.values()))
    v={k:int(x*d) for k,x in row.items() if x}
    g=gcd(*v.values())
    if g>1:v={k:x//g for k,x in v.items()}
    return v
class Matrix:
    def __init__(self,rows):
        self.piv={};self.ordinal={}
        self.extend(rows)
    def rem(self,r):
        z=normal(r)
        while True:
            k=min(self.piv.keys()&z.keys(),key=self.ordinal.get,default=None)
            if k is None:return z
            p=self.piv[k]
            z=normal(add((p[k],z),(-z[k],p)))
    def extend(self,rows):
        freq=Counter(k for row in rows for k in row)
        for row in sorted(rows,key=lambda a:(len(a),sum(map(abs,a.values())))):
            z=self.rem(row)
            if z:
                k=min((k for k in z if k!=-1),key=lambda j:(freq[j],abs(z[j]),-j))
                self.ordinal[k]=len(self.piv)
                self.piv[k]=z
    def rk(self):return len(self.piv)
    def prove(self,*pairs):assert not self.rem(add(*pairs)),pairs
def rank(rows):return Matrix(rows).rk()
one={-1:1}
lp,cost,allow=runpy.run_path(str(top/'constrained'/'face_check.py'))['exposed'](True)
eqs=[{k:v for k,v in row.items() if k in allow}|{-1:-lo}
    for row,(lo,hi) in zip(lp.rows,lp.bounds,strict=True) if lo==hi]
assert len(eqs)==57799 and len(allow)==10859
M=Matrix(eqs)
assert M.rk()==9024
types=defaultdict(dict)
for k in allow:
    key=lp.var[k]
    if len(key)!=4 or not M.rem({k:1}):continue
    u,b,c,z=key
    if c!=-2:
        t=list(Y[z])
        if c>=0:t.remove(c)
        z=tuple(t)
    assert (c,z) not in types[u,b]
    types[u,b][c,z]=k
br=set(types)
pure={b for b,row in types.items() if all(c<0 and z!=A for c,z in row)}
assert (len(br),len(pure))==(1049,926)
def var(b,c,z):
    k=types[b].get((c,z))
    return {k:1} if k is not None else {}
def S(b,v):return var(b,-1,v)
def P(b,v):return var(b,-2,v)
def F(b,c,v):return var(b,c,v)
def DT(b,v):return add((3,P(b,v)),*((-1-v.count(t),S(b,w(*v,t))) for t in A))
def foot(b):return {v for v in X if DT(b,v)}
def tstar(j):return {cross(i,j) for i in J-{j}}
layers=json.loads((top/'exact/data/machine179.json').read_bytes())['layers'][0]
groups={};skips={};mu0=None
for x,layer in zip(Y,layers,strict=True):
    for c in A:
        raw=Counter()
        for row in layer['next_skip'],layer['next_read'][c]:
            raw.update({int(j):Q(v) for j,v in row.items()})
        assert min(raw.values())>0 and sum(raw.values())==1
        z=w(*x,c)
        if x==A and c==0:mu0=raw
        for j in raw:
            can=set(choose(z,5))
            skips[j]=skips.get(j,can)&can
        for b in A:
            g=b,w(*z,b),tuple(sorted(raw.items()))
            groups[g]={(j,u) for j in raw for u in (-1,b)}&br
for i in I:
    assert C(A+(0,),q(i))==1 and {u for u in mu0 if q(i) in skips[u]}=={s[i]} and skips[s[i]]=={q(i)}
    assert Q(56,21)/mu0[s[i]]==Q(896,41)
mus=[{lp.var.index(('k',s[i])):41,-1:-896} for i in I]
M.extend(mus)
print('Rank with seventh law',M.rk())
g0={g:t for g,t in groups.items() if t<=pure}
hist={g[1] for g in g0}
assert (len(groups),len(g0),len(hist),len(set.union(*g0.values())))==(1070,911,315,890)
assert hist=={z for z in multicomb(A,7) if len(set(z))<5}
keep={z for z in hist if not any(C(z,y(i,j)) and C(z,w(i,i,k,k,l)) for i,j,k,l in perms(I))}
good={g:t for g,t in g0.items() if g[1] in keep}
A0=set.union(*good.values())
all_at_keep=set.union(*(t for g,t in groups.items() if g[1] in keep))
assert (len(keep),len(A0))==(275,790)
print('275 good histograms, eligible groups',len(good),'A0',len(A0),'if unrestricted groups',len(all_at_keep),'outside A0',sorted(all_at_keep-A0))
rs={z:{Y.index(t):C(z,t) for t in set(choose(z,5))} for z in keep}
assert rank(list(rs.values()))==125
for z,r in rs.items():
    for v in multicomb(A,4):
        assert 3*C(z,v)==sum((v.count(c)+1)*r.get(Y.index(w(*v,c)),0) for c in A)
singles={b for b in pure if set(types[b])<={(-2,U(j)) for j in A}}
assert len(singles)==20
singlerows=[]
for b in singles:
    row={}
    for _,v in types[b]:
        factors=[x for x in (1,4) if not M.rem(add((5,P(b,v)),(-56*x,one)))]
        assert len(factors)==1
        row[A.index(next(c for c in A if c not in v))]=factors[0]
    singlerows.append(row)
assert rank(singlerows)==5
Fmn={(a,-1) for a in (133,170,135,174,137,176,139,177)}
Fmn|={(a+o,-1) for a in (65,62,60,88,71,69,92,79,73,94,81,76) for o in (0,1)}
Fmn|={(s[j]+b,i) for i,j in perms(I,2) for b in (3,4,5)}
Cs={(s[j]+b,i) for i,j in perms(I,2) for b in (0,2)}
early=A0|Fmn|Cs|singles
extra={b for b in pure-early if foot(b)&D}
assert extra=={(s[i]+1,-1) for i in I}|{(s[i]+2,0) for i in I}
selected=early|extra
assert selected<=pure and len(selected)==854 and len(Fmn-A0)==12
print('846 to 854',sorted(extra),'FMN outside A0',len(Fmn-A0))
for i,j,t,l in perms(I):
    pair={(-1,q(j)),(-1,w(0,0,i,i,t))}
    assert rank([r for z,r in rs.items() if not all(Y.index(v) in r for _,v in pair)])==125
    assert {b for b in selected-A0 if pair<=types[b].keys()}=={(s[j],i)}
    assert all(not pair<=types[b].keys() for b in Fmn)
for b in selected:
    Qs={j for j in I if S(b,q(j))}
    assert len(Qs)<=1
    for j in Qs:assert foot(b)&D<=tstar(j)
def marks():
    bad=defaultdict(set)
    for i,j,t,l in perms(I):
        p=L(i,t); yy=y(i,j)
        M.prove((1,S(p,yy)),(-2,one)); assert not P(p,a(i,l))
        for b in pure:
            if not S(b,yy):continue
            forbidden=(types[p].keys() & types[b].keys())-{(-1,yy),(-2,U(j)),(-2,a(i,t)),(-2,n(i,j))}
            if forbidden:bad[b].add(((i,j,t,l),tuple(sorted(forbidden))))
        others={H,J1,J2,*map(B,I),*(DD(k) for k in J-{i}),*(E(k) for k in J-{i}),*(L(k,g) for k,g in perms(J-{i},2))}
        assert all(not S(x,yy) for x in others)
    return bad
bad=marks()
assert not set(bad)&selected
print('926 overextension breaks intersections on',len(bad),'branches,',sum(map(len,bad.values())),'instances. First:',min(bad),sorted(bad[min(bad)])[0])
print('All 72 outside B violate the intersections?',set(bad)==pure-selected)
print('24 exact rational rank tests, q supports, O supports, marked differences PASS')
T={J1,J2,*map(E,I),*map(DD,I),*(L(i,t) for i,t in perms(I,2))}
for b in T|{H,*map(B,I)}:
    assert b not in pure
    assert all(c<0 or v!=U(c) and v in {U(i) for i in A} for c,v in types[b])
    if b in T:assert not foot(b)&D
for i,t in perms(I,2):
    weights=[(42,L(i,t)),(42,DD(i)),(28,E(t)),(-5,J1),(Q(-28,3),J2)]
    M.prove(*((r,S(b,A)) for r,b in weights))
    for c in A:
        for j in A:M.prove(*((r,F(b,c,U(j))) for r,b in weights))
    assert foot((s[t],i))-D=={n(i,t),*(a(i,x) for x in J-{i,t})}
    assert foot((s[t],i))&D<=tstar(t) and not P((s[t],i),cross(i,t))
    assert {v for c,v in types[s[t],i] if c==-1 and any(C(v,e) for e in D)}=={q(t),*(w(0,0,i,i,l) for l in J-{i,t})}
for v in D:M.prove((1,DT(H,v)),(-3,one))
for i in I:
    assert not foot(B(i))-D and not foot(H)-D
    assert {z for z in types[B(i)] if z[0]<0}=={(-1,A),*((-1,q(j)) for j in J-{i}),*((-2,d(i,j)) for j in J-{i})}
    M.prove(*((41,S(B(i),q(j))) for j in J-{i}),*((41,P(B(i),d(i,j))) for j in J-{i}),(-672,one))
    M.prove(*((41,S((s[j],i),q(j))) for j in J-{i}),*((-41,P(B(i),d(i,j))) for j in J-{i}),(-336,one))
    for j in J-{i}:
        M.prove((41,S((s[j],i),q(j))),(41,S(B(i),q(j))),(-336,one))
        M.prove((1,DT(B(i),cross(i,j))),(1,S(B(i),q(j))))
    for v in D:M.prove((41,DT(B(i),v)),(336,one),*((c,DT((s[j]+o,i),v)) for j in J-{i} for c,o in [(41,0),(15,2)]))
print('12 projection identities and individual edge identities PASS')
cases=[]
for k in range(5):
    for m in range(148,182):
        for h in range(7):
            if m<146+4-k+h or k and h<2:continue
            for z in range(182-m):
                if z+h<3 or k and h==2 and z<2+int(k==4):continue
                if m+29+z+(k+1)//2+int(k%2==0 and z==0)<182:cases.append((k,m,h,z))
assert cases==[(3,150,3,0),(4,149,3,0),(4,149,3,1)]
print('survivors',cases)
# Check the stronger inequality in the quotient directly, without using the
# advertised eight coefficients. Add all zero-crossing equations only for B.
for l in (2,3,4):
    matched={d(1,l),d(*(J-{1,l}))}
    L0=Matrix([])
    L0.piv=M.piv.copy();L0.ordinal=M.ordinal.copy()
    L0.extend([v for b in selected for z in D-matched if (v:=DT(b,z))])
    done=0
    for i,r,j,k in perms(I):
        if d(i,r) not in matched:continue
        p=R(i,r)
        assert not S(p,A) and not F(p,0,U(0)) and {v for c,v in types[p] if c==i}=={U(i)}
        assert {c for c in A if F(p,c,U(c))}=={i}
        for t in J-{i,r}:
            for c in A:
                for v in {z for b in (p,R(i,t)) for h,z in types[b] if h==c}:
                    M.prove((1,F(p,c,v)),(-1,F(R(i,t),c,v)))
            skip=w(0,0,r,r,t)
            assert {v for h,v in types[p] if h==-1 and C(v,d(r,t))}=={q(i),skip}
            assert DT(p,d(r,t))==add((3,P(p,d(r,t))),(-2,S(p,skip)),(-1,S(p,q(i))))
            forbidden={H,*map(B,I),*((s[i],t) for i in I for t in (-1,0)),*(R(i,t) for i in I for t in A if t!=r or i==t)}|T
            assert not any(S(b,skip) for b in forbidden)
        L0.prove((672,one),(276,P(p,d(j,k))),(246,P(B(r),d(i,r))),(276,P(R(i,i),U(i))),(369,P((s[r],-1),d(j,k))),
            *((690,P(p,d(r,t))) for t in (j,k)),*((-460,S(p,w(0,0,r,r,t))) for t in (j,k)))
        done+=1
    assert done==8
    print('matching',sorted(matched),'rank',L0.rk(),'consistent, 8 identities and supports PASS')
print('All independent tests PASS')
