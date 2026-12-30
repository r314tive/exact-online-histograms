"""Recompute local separated ranks and shared square at the old contact or (--plateau) at the plateau.
Uses the source's row selection, but reconstructs physical contacts directly
from the joint skip/read law on each label. No tolerance or floating point.
Run from unrestricted with python3 -IBS ref-rank-near/rank.py.
"""
from pathlib import Path
from itertools import combinations, combinations_with_replacement
from functools import cache
import os,runpy,sys
assert __debug__
wd=Path(__file__).resolve().parent
load=runpy.run_path(str(wd/'replay.py'))
assert sys.argv[1:] in ([],['--plateau'])
plateau=bool(sys.argv[1:])
doc,axes,Q,D,d=load['witness'](plateau)
t=2 if plateau else 4
for f in ['rank187/premises.py','common/rows.py','../constrained/face_check.py']:
    load['load_code'](f)
env=runpy.run_path(str(wd.parent/'rank187/premises.py'))
A=set(range(5));I=A-{0}; K={1:44,2:33,3:26,4:20}
_,T,L=doc['layers']
hist=list(combinations_with_replacement(range(5),5))
old=list(combinations_with_replacement(range(5),4))
def edge(i,j,k):return tuple(sorted([i,i,*(A-{i,j,k})]))
coordinates={i:{edge(i,j,k):{j,k} for j,k in combinations(A-{i},2)} for i in A}
all30=set().union(*coordinates.values())
assert len(all30)==30
def word(v):return ''.join(map(str,v))
def coord(x):return ''.join(map(str,sorted(x)))
@cache
def used(s,c):
    return {int(i):Q(v) for i,v in (T[s]['next_skip'] if c==-1 else T[s]['next_read'][c]).items()}
def labels(rows):return set().union(*(set(used(*z))for z in rows))
selected=labels(env['all854']); ext=labels(env['ord54'])-selected
print('selected',len(selected),'external',len(ext),sorted(ext))
directions={(i,c,j):list(map(Q,v)) for _,i,c,j,*v in axes}
motion={i for i,c,j in directions if any(directions[i,c,j][:4])}
pair={186,187}
assert pair<=motion and pair<=set(used(K[t],t))
for (label,c,j),vec in directions.items():
    if label in pair:assert directions[373-label,c,j]==[-a for a in vec]
assert not pair&labels(env['ord54'])
def read(i,c,v):return Q(L[i]['read'][c].get(str(hist.index(tuple(sorted((*v,c))))),0))
def skip(i,y):return Q(L[i]['skip'].get(str(hist.index(y)),0))
P=[{v:min(read(i,c,v)for c in A)for v in old}for i in range(len(L))]
S=[{hist[int(j)]:Q(v)for j,v in x['skip'].items()}for x in L]
def forms(p,s):
    physical={v for v in all30 if p[v]}|{v for y in s for v in combinations(y,4) if v in all30}
    signed={v:3*p[v]-sum((1+v.count(c))*s.get(tuple(sorted((*v,c))),0)for c in A)for v in physical}
    return physical,{v:x for v,x in signed.items() if x}
forms_by={i:forms(P[i],S[i])for i in range(len(L))}
pure={i for i in range(len(L))if sum(P[i].values())+sum(S[i].values())==1 and tuple(range(5)) not in S[i]}
assert selected<=pure and motion&selected<=pair
assert all({word(v)for v,x in P[i].items() if x}=={word(edge(0,1,j))for j in I-{1,t}}and{word(y)for y in S[i]}=={'00234'}for i in pair)
assert motion&set(used(45,-1)) and all(not motion&set(used(K[i]+1,-1)) for i in [2,3,4])
print('pair selected',sorted(pair&selected),'root movers',sorted(motion&set(used(45,-1))))
def rank(rows):
    echelon={}
    for source in rows:
        rem=dict(source)
        while rem:
            x=min(rem)
            if x not in echelon:
                echelon[x]={w:v/rem[x]for w,v in rem.items()}
                break
            t=rem[x]
            for w,v in echelon[x].items():
                rem[w]=rem.get(w,0)-t*v
                if not rem[w]:del rem[w]
    return len(echelon)
def decompose(i,rows,axes):
    lines={p:[]for p in A-{i}}
    for j,(phys,vec)in rows.items():
        lhs={v:x for v,x in vec.items()if v not in axes}
        if not lhs:continue
        support=vec if i else phys
        assert len(support)>=2
        p,=set.intersection(*(coordinates[i][v]for v in support))
        lines[p].append(lhs)
    dims={p:rank(rows) for p,rows in lines.items()}
    ks=len(axes)+sum(dims.values())
    print('block',i,'axes',sorted(map(word,axes)),'off-axis',sorted(map(word,coordinates[i].keys()-axes)),'dimensions',dims,'rank',ks)
    return ks,lines
local=[]
for i in sorted(I):
    confined={l:forms_by[l]for l in selected-pair if forms_by[l][0] and forms_by[l][0]<=coordinates[i].keys()}
    axs={next(iter(v))for _,v in confined.values() if len(v)==1}
    ks,lines=decompose(i,confined,axs)
    local.append(ks)
    if i==1:
        for l,(phys,vec) in sorted(confined.items()):
            if vec.keys()-axs:
                print(' root label',l,'physical',sorted(map(word,phys)),'signed',{word(v):str(x) for v,x in sorted(vec.items())})
    else:
        assert all(not vv for p,vv in lines.items() if p!=1)
        assert all(len(v)==3 and len(set(v.values()))==1 for v in lines[1])
print('locals',local,'saturation',len(ext)-6+sum(local))
assert local==[5+int(plateau),4,4,4] and len(ext)==10-int(plateau)
shared=coordinates[0]
rows={}
for i in sorted(pure-motion):
    phys,vec=forms_by[i]
    phys=phys&shared.keys()
    if not phys:continue
    centre=set.intersection(*(shared[v]for v in phys))
    if not centre:continue
    if len(phys)>1:
        assert not any(y.count(0)==2 and len(set(y))==3 and max(y.count(z)for z in I)==2 for y in S[i])
    rows[i]=(phys,{v:x for v,x in vec.items()if v in shared})
wide={i for i in labels([(75,0),*((K[v],v)for v in I)])-pair if forms_by[i][0]&shared.keys() and i not in rows}
assert not wide
# Compensation is in the ratio 1:1, so only support and the ray matter here.
pc={v:P[186][v]+P[187][v] for v in old}
sc={v:S[186].get(v,0)+S[187].get(v,0)for v in S[186].keys()|S[187].keys()}
rows['combined']=forms(pc,sc)
axs={next(iter(v)) for p,v in rows.values()if len(p)==1 and v}
ks,lines=decompose(0,rows,axs)
assert ks==6 and {coord(shared[v])for v in axs}=={coord({1,t}),coord(I-{1,t})}
assert all(vv and all(len(v)==2 and len(set(v.values()))==1 for v in vv)for vv in lines.values())
print('PASS compressed square, shared axes rt,jk, r=1, t=',t,'no marks or wide suppliers')
# Recover beta_i directly on the equal corner mixture.
betas={}
weights={}
for i in sorted(I):
    u=tuple(sorted(A-{i}))
    supplier=165+5*i
    di=Q(123)/2*used(K[i],0)[supplier]
    weights[i]=di
    assert all(69*used(K[i]+1,v)[supplier]==di for v in I-{i})
    ti=69*sum(x*P[l][u] for l,x in used(K[i]+1,i).items())
    betas[i]=di*P[supplier][u]-ti
    print('i',i,'supplier',supplier,'weight',di,'T',ti,'beta',betas[i])
F=D*(3+10*(D-10)/(D-4))
xi=weights[t]-(2*D+d)/3
assert xi==0
assert all(betas[i]+betas[j]<=11 for i,j in combinations(I-{1},2))
margin=sum(betas[i] for i in I-{1})+betas[t]-(F+8*D-97+2*xi)
print('weighted comparison surplus',margin,'xi_t',xi)
if plateau:
    assert {betas[i]for i in [2,3,4]}=={Q(11)/2}
    assert F==36 and 4*D-36+xi<=betas[t]<=Q(11)/2 and xi<=(83-8*D)/2
    print('PASS rank six on plateau, beta=11/2, d_t reaches its lower bound')
else:
    assert {betas[i]for i in (2,3)}=={Q(4),Q(47)/8}
    assert F==Q(279)/8 and margin==0
    print('PASS boundary rank five at F=279/8, tight weighted lower bound')
