"""Exact exposed-face basis and finite row notation for this supplement."""
from pathlib import Path
from itertools import permutations, combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from fractions import Fraction as Q
import sys, runpy, os, platform
from hashlib import sha256
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parents[2]
for p,a in [('exact/data/machine179.json','954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'),('constrained/mean-face.json','58788c1d0eaf794778c425f4fe949f72b62a6d75733fec72ec5044840be8d166')]:
    assert a==sha256((root/p).read_bytes()).hexdigest()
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
J=(22,4)
Jp=(75,-1)
def E(i):return 75,i
def L(i,j):return 132+2*i,j
def D(i):return 132+2*i,-1
def n(i,j):return word(i,i,*notin(i,j))
def a(i,x):return word(0,i,i,x)
def proj(z,v):
    return lin((3,P(z,v)),*((-1-v.count(c),S(z,word(*v,c)))for c in A))
def foot(z):
    return {v for c,t in sp[z] for v in ([t] if c==-2 else combinations(t,4) if c==-1 else []) if len(set(v))==3}
def edges(i):
    return {t for t in X if len(set(t))==3 and t.count(i)==2}
def isolate(i):return {ab for ab in pure if foot(ab) and foot(ab)<=edges(i)}
def locDelta(z,i,l,r):
    return lin((3,P(z,word(i,*(set(A)-{l,r})))),(-1,S(z,sub(i,l))),(-1,S(z,sub(i,r))))
H=(75,0)
def B(i):return K[i],i
def C(i,j,v):
    return lin((-Q(41,336),proj((K[j],i),v)),(-Q(15,336),proj((K[j]+2,i),v)))
shared=edges(0)
assert len(shared)==6

def Z(i,p):
    assert i in I and p in A and p!=i
    if not p:
        s,t=[(133,170),(135,174),(137,176),(139,177)][i-1]
    else:
        s=[[0,65,62,60],[88,0,71,69],[92,79,0,73],[94,81,76,0]][i-1][p-1]
        t=s+1
    return (s,p),(t,p)
def local(i):
    return {(-1,sub(i,p))for p in A if p!=i}|{(-2,w)for w in edges(i)}
def short(v):return ''.join(map(str,v))
def fmt(k):return ('S' if k[0]==-1 else 'P' if k[0]==-2 else 'F'+str(k[0])+'.')+short(k[1])
def support(z,S=None):
    return ','.join(sorted(fmt(a)for a in (sp[z] if S is None else sp[z]&S)))
