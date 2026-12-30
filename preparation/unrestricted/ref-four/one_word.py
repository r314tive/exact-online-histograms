"""Finite premises for the strengthened b=3 obstruction. Depends on common/rows.py only."""
from pathlib import Path
import runpy, os, sys, json, gzip, platform
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product, combinations
from hashlib import sha256
assert __debug__ and sys.flags.isolated
print(sys.version,platform.platform(),'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
root=Path(__file__).resolve().parents[1]
env=runpy.run_path(str(root/'common/rows.py'))
sp=env['sp']; K=env['K']; Y=env['Y']; U=env['U']; V=env['V']; S=env['skip']
M=env['M']; h=env['h']; R=env['R']; F=env['F']; eq=env['eq']
A=range(5)
I={1,2,3,4}
def word(*letters):return tuple(sorted(letters))
def N(i):return K[i],0
def Z(i):return K[i]+1,0
def T(t):return (0,0,0,t)
def events(z,c):
    return {v if a==-1 else word(c,*v)for a,v in z if a in (-2,-1,c)}
def sources(z,c,y):
    return {(a,v)for a,v in z if a in (-2,-1,c)and (v if a==-1 else word(c,*v))==y}
def push(r,c):
    out=Counter()
    for row in [r['next_skip'],r['next_read'][c]]:
        for l,v in row.items():out[int(l)]+=Q(v)
    return +out
old=json.loads(gzip.decompress((root/'stop-seven/split-16-3.json.gz').read_bytes()))[0]
new=json.loads(gzip.decompress((root/'ref-displaced/spectrum/spectrum188.json.gz').read_bytes()))[0]
for m in [old,new]:
    assert m['layers'][0]==json.loads((root.parent/'exact/data/machine179.json').read_bytes())['layers'][0]
def first(w):
    w=tuple(map(int,w))
    return push(old['layers'][0][Y.index(tuple(sorted(w[:5])))],w[5])
def terminal(doc,w):
    out=Counter()
    for s,x in first(w[:6]).items():
        for label,y in push(doc['layers'][1][s],int(w[6])).items():out[label]+=56*x*y
    return +out
for i,w in enumerate(['002344','001344','001244','001233','012340'],1):
    mu=first(w)
    weights=tuple((672*mu[K[j]],672*mu[K[j]+1])for j in sorted(I))
    if i<=4:assert all(w==((82,92)if j==i else(0,0))for j,w in enumerate(weights,1))
    else:assert len(set(weights))==1 and weights[0][0]>0 and not weights[0][1]
    print('PASS history',w,'special weights x672',[(int(x),int(y))for x,y in weights])
for r in I:
    assert sp[h(r)]<=sp[Z(r)]
    assert sp[h(r)]=={(-1,S(r)),(-2,U[r])}|{(-2,V(r,j))for j in I-{r}}
    eq(*[(Q(123,112),F(N(r),0,T(t)))for t in I-{r}],(-3,F((75,0),0,U[r])))
    for t in I:
        assert {(r,V(r,j))for j in I-{r}}-sp[R(t,t)]
        if t!=r:assert (r,U[r])not in sp[R(t,t)]
    for j in I-{r}:
        a,b=sorted(I-{r,j}); v=V(r,j)
        d=set.intersection(sp[N(j)],*(sp[R(j,x)]for x in I-{j}))
        assert events(d,r)&events(sp[h(r)],r)=={S(j)}
        assert sum((-2,V(r,t))in sp[M(j)]for t in I-{r})<=1
        for c in A:
            assert events(sp[M(r)],c)&events(sp[M(j)],c)=={word(c,*v)}
            common=set.intersection(*(events(sp[z],c)for z in [N(r),N(j),Z(r),Z(j)]))
            assert common=={word(c,*T(a)),word(c,*T(b)),word(0,*v),word(c,*v)}
        # The third candidate output at c=0 is forced to have zero increment.
        for z in [Z(r),Z(j)]:
            assert sources(sp[z],0,word(0,*v))=={(-1,word(0,*v)),(-2,v)}
        assert sources(sp[Z(j)],j,word(0,*v))=={(-1,word(0,*v))}
        assert sources(sp[Z(j)],j,word(j,*v))=={(-2,v)}
        for t in [a,b]:
            assert sources(sp[N(r)],0,word(0,*T(t)))=={(-2,T(t)),(0,T(t))}
            for c in A:
                if c==0 or c==r:continue
                allowed={(-2,T(t)),(c,T(t)),(-1,word(c,*T(t)))}
                assert sources(sp[N(r)],c,word(c,*T(t))) <= allowed
        for t in I-{r}:
            x,y=sorted(I-{r,t})
            assert sources(sp[N(r)],r,word(r,*T(t)))=={(-2,T(t))}
            assert sources(sp[N(r)],r,word(0,0,0,x,y))=={(-1,word(0,0,0,x,y))}
print('PASS all universal supports and four exposed F0(H) identities')
def support(doc):
    inc={l:set()for l in range(188)}
    for s,r in enumerate(doc['layers'][1]):
        for a,row in enumerate([r['next_skip']]+r['next_read'],-1):
            for l,x in row.items():
                if Q(x)>0:inc[int(l)].add((s,a))
    return {l:set.intersection(*(sp[z]for z in rows))for l,rows in inc.items()},inc
supp,inc=support(old)
for i in I:
    assert {l for l,z in inc.items()if N(i)in z and h(i)in z}==({186}if i==1 else set())
    assert {l for l,z in inc.items()if N(i)in z and any(a>=0 and v in {T(t)for t in I-{i}}for a,v in supp[l])}=={162+5*i}
H=(75,0)
assert {l for l,z in inc.items()if H in z and (0,U[1])in supp[l]}=={155,156,157}
print('PASS fixed r=1, E1=167. Only labels 155,156,157 can supply F0(H,U1)')
w='0001234'
Y0=word(0,*U[1])
counts=[sum(word(*s)==Y0 for s in combinations((*map(int,w),c),5))for c in A]
capacity=counts[0]-min(counts)
row=terminal(old,w)
assert capacity==3 and (row[139],row[153])==(2,1) and min(row[l]for l in [155,156,157])>0
for l in [139,153]:
    assert all(v==U[1]and a!=-1 for a,v in supp[l] if a in (-2,-1,0))
assert row[139]+row[153]==capacity
print('PASS history 0001234, output 00234, x56 totals',counts,'read capacity at c=0',capacity)
print('PASS forced label weights x56',[(l,str(row[l]))for l in [139,153,155,156,157]])
print('PASS F0(H,U1)=0 for old table, excluding ALL b=3 by the common-support argument')
new_supp,inc=support(new)
assert (0,U[2])in new_supp[153]
print('New table permits F0(label 153,U2), with actual probability',new['layers'][2][153]['read'][0][str(Y.index(word(0,*U[2])))])
print('New F0(H,U1) contributors allowed',sorted(l for l,z in inc.items()if H in z and (0,U[1])in new_supp[l]))
