"""Finite bridge checks for edits.tex, independent of slicelower's case code."""
import os,platform,sys,json,runpy
from pathlib import Path
from collections import defaultdict, Counter
from itertools import combinations as choose, product
from fractions import Fraction as Rat
from hashlib import sha256
if not __debug__: raise SystemExit('use python3 -IBS')
Udir=Path(__file__).resolve().parents[1]
print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
d=runpy.run_path(str(Udir/'common'/'rows.py'))
A,I,V,U,sp,K,F,unit,eq,word,pure=(d[t] for t in ('A','I','V','U','sp','K','F','unit','eq','word','pure'))
W=lambda i:(0,)+U[i]
M=lambda i:(K[i],-1)
N=lambda i:(K[i],0)
P=lambda i:(K[i]+1,0)
Q=lambda i:(K[i]+1,i)
H=lambda i:(K[i]+1,-1)
R=lambda i,j:(K[i]+1,j)
E={V(i,j) for i,j in choose(I,2)}
T={(0,0,0,i) for i in I}
rv=lambda z,c:{v for x,v in sp[z] if x==c}
stars=lambda i:{V(i,j) for j in I if i!=j}
r=[R(i,j) for i,j in product(I,repeat=2) if i!=j]
baseV={M(i) for i in I}|{Q(i) for i in I}|set(r)
baseT={P(i) for i in I}|{N(i) for i in I}
other4=[(s,i) for s,i in zip((119,129,132,141),I)]
allV={z for z in sp if any(rv(z,c)&E for c in A)}
allT={z for z in sp if any(rv(z,c)&T for c in A)}
assert allV==baseV|{N(i) for i in I}
assert allT==baseT
assert all(z[0] in K.values() for z in allV if z[1] in {-1,0})
assert all(any(not (rv(z,c)&rv(y,c)) for c in A) for z,y in choose(baseT,2))
print('V and T residual supports exactly',len(allV),len(allT),'T private and V excluded from Z')
for z in other4:
    assert rv(z,0)=={U[0]} and not (rv(z,-2)&E)
    for j in I:
        eq((1,F(z,j,U[j])),(-Rat(4,9)*(z[1]!=j),unit))
for z in baseV|baseT:
    assert U[0] not in rv(z,0),z
print('auxiliary rank 4, U0 exclusion on all 28 V or T rows')
for i in I:
    assert rv(N(i),i)=={U[i]}
    assert H(i) in pure and rv(H(i),-2)&E==stars(i)
    for z in [P(i),N(i),*[R(i,j) for j in I if j!=i]]:
        assert rv(z,-2)&E==stars(i)
    for j in I:
        if j==i:continue
        v=V(i,j)
        assert v not in rv(N(i),i)|rv(P(i),i)|rv(R(i,j),i)
        assert {k for k in I if v in rv(Q(k),j)}=={i}
        assert {k for k in I if v in rv(M(k),j)}=={j}
        assert {k for k in I if v in rv(N(k),j)}=={i}
        assert {z for z in r if v in rv(z,j)}=={R(i,t) for t in I if t!=i}
        assert rv(Q(i),j)&rv(M(j),j)=={v}
        assert len(rv(N(i),j)&rv(M(j),j))<=1
        for t in I:
            if t==i:continue
            assert rv(R(i,t),i)=={U[i]} and rv(R(i,t),j)<=stars(i)
for z,y in choose([M(i) for i in I]+r,2):
    if z[0]!=y[0]:assert any(not(rv(z,c)&rv(y,c)) for c in A)
print('Q witness exclusion, M,R incompatibility, N/P/R input i and lambda exclusions')
def load(p):
    data=(Udir/p).read_bytes()
    print(sha256(data).hexdigest(),p)
    return json.loads(data)
def get(table):
    return {(s,b):{int(l):Rat(x) for l,x in row.items()} for s,item in enumerate(table['layers'][1])
            for b,row in enumerate([item['next_skip'],*item['next_read']],-1)}
ref=load('refute180/step186/static187.json')
tr=get(ref)
used=defaultdict(set)
for z,row in tr.items():
    if z in {N(i) for i in I}:continue
    for l,t in row.items():
        assert t>0
        used[l].add(z)
def ban(l,coord):return {z for z in used[l] if coord not in sp[z]}
skips=dict(zip(I,(29,23,21,20)))
for i,l in skips.items():
    x,y,z=U[i][1:]
    disjoint=set()
    for wb in ((0,0,0,0,x,y,z),(0,0,0,x,x,z,y),(0,0,0,y,y,z,x)):
        st=ref['layers'][0][d['Y'].index(tuple(sorted(wb[:5])))]
        reach=Counter({int(k):Rat(v) for k,v in st['next_skip'].items()})
        reach.update({int(k):Rat(v) for k,v in st['next_read'][wb[5]].items()})
        rows={(s,a) for s in reach for a in (-1,wb[6])}
        assert not rows&(disjoint|{N(t) for t in I})
        disjoint.update(rows)
        assert i not in wb and i not in W(i)
        target=Rat(sum(tuple(sorted(r))==W(i) for r in choose(wb+(i,),5)),56)
        assert sum(reach[s]*tr[s,a].get(l,0) for s,a in rows)==target==Rat(6,56)
        assert all(len(ban(m,(-1,W(i))))>=3 for r in rows for m in tr[r] if m!=l)
print('unit W laws by three disjoint histories per label')
for l in range(162):
    assert len(used[l]-baseT-baseV)>=3
    assert len(ban(l,(0,U[0])))>=3
    if l in skips.values():continue
    for v,w in choose(E,2):
        assert len(ban(l,(-2,v))|ban(l,(-2,w)))>=3
    for i in I:
        for v in stars(i):
            for coord in sp[H(i)]-{(-2,v)}:
                assert len(ban(l,(-2,v))|ban(l,coord))>=3,(i,l,v,coord)
print('0..161 exclude all V/T residuals, F0(U0), pairs of preparations, mixed V on h even for b=2')
for i in I:
    for j in I:
        if i==j: continue
        only=170+5*(i-1)
        z=R(i,j)
        assert only in tr[z]
        assert set(tr[z])-{only}<=set(range(162))
        assert all(l in skips.values() or len(ban(l,(-2,V(i,j))))>=3 for l in set(tr[z])-{only}), (z,only,tr[z])
        if i==1:assert 69*tr[z][only]==2
print('all 12 R rows have one residual candidate, also unique possible V_ij preparation')
rows1={H(2),H(3),R(3,1)}
rows2={H(4),R(4,2),R(4,3)}
for l in range(162,166):
    assert len(used[l]-baseT-baseV-rows1-rows2)>=2
    for v in E:assert len(ban(l,(-2,v))-rows1-rows2)>=2
print('162..165 at least two bans outside both groups')
for name in ['fixed19','one18','three16','five15','seven14']:
    data=load('slicelower/'+name+'.json')
    tab=get(data)
    for z in tr:
        if tab[z]==tr[z]:continue
        if sorted(tab[z].values())==sorted(tr[z].values()):
            print('rowwise permutation',z,'from',tr[z],'to',tab[z])
    for i in I:
        l=167+5*(i-1)
        assert list(tr[N(i)])==[l] and l not in used
        assert {z for z,t in tab.items() if l in t}=={N(i)}
        assert sum(tab[N(i)].values())==sum(tr[N(i)].values())
        for donor in set(tab[N(i)])-{l}:
            assert any(donor in row for z,row in tab.items() if z not in {N(t) for t in I})
print('all private targets and reachability of donors after arbitrary restorations')
