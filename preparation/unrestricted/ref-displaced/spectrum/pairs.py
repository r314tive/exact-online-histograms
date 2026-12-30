"""Verify the finite law conditions, profiles and global Lipschitz constants for each example.
The four p cells share 19 interpolation points. One more point is checked per member.
"""
from pathlib import Path
import runpy, os, sys, platform, hashlib,json
from fractions import Fraction as Q
from itertools import permutations, product
from math import lcm
from collections import Counter
assert sys.flags.isolated and __debug__
root=Path(__file__).resolve().parent
print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
e=runpy.run_path(str(root/'spectrum.py'))
V=[tuple(Q(int(i==j))for j in range(4))for i in range(4)]
P=V+[(Q(1,4),)*4]
A=range(5)
I=range(4)
Lp,Lq=Q(11,20),Q(9,386)
def laws(row,c):
    out=Counter({int(y):Q(v) for y,v in row['skip'].items()})
    out.update({int(y):Q(v) for y,v in row['read'][c].items()})
    assert min(out.values())>=0 and sum(out.values())==1
    return out
def minus(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))
def diffs(rows):
    return {minus(x,y) for x,y in permutations(rows,2)}
def nn(v):return sum(abs(x) for x in v)
def rates(z,c):
    data={t:laws(row,c) for t,row in z.items()}
    active=set().union(*(row.keys() for row in data.values()))
    den=lcm(*(x.denominator for m in data.values()for x in m.values()))
    a={t:tuple(int(m[y]*den) for y in active) for t,m in data.items()}
    if len(set(a.values()))==1:return (Q(),)*5
    dp=set()
    dp0=set()
    for b in I:
        cross=[a[j,b] for j in I]
        dp0|=diffs(cross)
        for i in I:
            tmp=list(cross)
            tmp[i]=tuple(4*mean-sum(coords)+coords[i] for mean,*coords in zip(a[4,b],*cross,strict=True))
            dp|=diffs(tmp)
    dq=set().union(*(diffs([a[j,b] for b in I]) for j in A))
    dp.add((0,)*len(active))
    dq.add((0,)*len(active))
    assert not any(sum(v) for v in dp|dq)
    p=max(map(nn,dp))
    q=max(map(nn,dq))
    if p+q<=2*den*Lp:joint=p+q
    else:joint=max(sum(abs(a+b) for a,b in zip(u,v,strict=True)) for u,v in product(dp,dq))
    return tuple(Q(x,2*den) for x in (p,q,joint,max(map(nn,dp0)),max(map(nn,diffs([a[0,b]for b in I])))))
def stationary(rows,y):
    return any(all(str(y) not in row['read'][c] for row in rows) for c in A)
allmoves=set(range(166,187))
q0={167,168,172,173,177,178,182,183}
p0=allmoves-(q0-{168})
docs={(i,j):e['example'](1,p,q) for i,p in enumerate(P) for j,q in enumerate(V)}
cases=list(product([1,9,10,11,12,13,14],[0,3,4,5,6,7]))
special={s:e['example'](s,P[4],V[0]) for s in cases}
sec=runpy.run_path(str(root.parents[2]/'constrained/section.py'))
both=list(docs.values())+list(special.values())
assert all(doc['layers'][:2]==e['doc']['layers'][:2]for doc in both)
assert all(all(doc['layers'][2][l]==e['doc']['layers'][2][l] for l in set(range(188))-allmoves) for doc in both)
sec['common'](both,range(188))
for l in range(188):
    zs=[d['layers'][2][l] for d in both]
    for y in set().union(*(set(row) for d in zs for row in d['read'])):assert stationary(zs,y)
print('PASS common minima of every preparation and every skip across all examples')
for s in cases:
    assert not set(k[0]for k in e['build'](s))-allmoves
    raw={ij:d['layers'][2]for ij,d in docs.items()}
    raw[4,0]=special[s]['layers'][2]
    rr={l:tuple(map(max,zip(*(rates({t:d[l]for t,d in raw.items()},c)for c in A)))) for l in sorted(allmoves)}
    assert tuple(map(max,zip(*rr.values())))==(Lp,Lq,Lp,Lp,Lq)
    p={l for l,v in rr.items() if v[0]}
    q={l for l,v in rr.items() if v[1]}
    assert p|q==allmoves and (len(p),len(q),len(p&q))==(14+s[1],7+s[0],sum(s))
    assert {l for l,v in rr.items() if v[3]}==p0
    assert {l for l,v in rr.items() if v[4]}==q0
    if s[1]==0:assert p==p0
    if s==(1,0):
      for l in p0:
        def profile(i,j,c):
            law=laws(raw[i,j][l],c)
            return tuple(law[y]for y in range(126))
        assert any(len({minus(profile(i,j,c),profile(0,j,c))for j in I})==1 and profile(i,0,c)!=profile(0,0,c) for c in A for i in [1,2,3])
    # Newly p-dependent labels change at the barycentre in every q_1>0 slice.
    for l in p-p0:
        assert any(laws(raw[4,0][l],c)!=laws(raw[0,0][l],c) for c in A)
    print('PASS pair',s,'S',sum(s),'p, q',len(p),len(q),'shared',*sorted(p&q))
if '--full' in sys.argv:
    ref=(root.parents[2]/'exact/data/machine179.json').read_bytes()
    assert hashlib.sha256(ref).hexdigest()=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
    assert json.loads(ref)['layers'][0]==e['doc']['layers'][0]
    for (i,j),doc in docs.items():
        if (i,j)!=(4,0):sec['verify'](sec['normalize'](doc),P[i],V[j],188)
    for s,target in special.items():
        print('special',s)
        sec['verify'](sec['normalize'](target),P[4],V[0],188)
    print('PASS all profiles, 19 common and 42 variant interpolation vertices')
