"""Recompute the 187-label upper witnesses directly from JSON, no project verifier.
Run using python3 -IBS witness.py. Only standard library modules.
"""
import json, os, sys
from pathlib import Path
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement as cwr, product, permutations
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import lcm, comb, factorial, prod
if not __debug__:raise SystemExit('enable assertions')
root=Path(__file__).resolve().parents[2]
print('Environment',sys.platform,__import__('platform').machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
A=tuple(range(5));I=A[1:];corners=list(product(I,I));K=(44,33,26,20)
Y=list(cwr(A,5)); X=list(cwr(A,4))
def read(path):
    raw=(root/path).read_bytes()
    print(path,sha256(raw).hexdigest())
    def unique(items):
        assert len(dict(items))==len(items)
        return dict(items)
    return json.loads(raw,object_pairs_hook=unique)
def vector(row,prefix=''):
    assert len(row[prefix+'read'])==5
    return {(c,int(j)):Q(x) for c,d in enumerate([row[prefix+'skip'],*row[prefix+'read']],-1)
            for j,x in d.items()}
def lin(*args):
    z=Counter()
    for a,r in args:
        if a:
            for t,x in r.items():z[t]+=a*x
    return {k:x for k,x in z.items() if x}
def law(vector,c):
    return {t:x for (a,t),x in vector.items() if a==c}
def total(row,c):
    return lin((1,law(row,-1)),(1,law(row,c)))
def check(row,n=126):
    assert all(0<=j<n and -1<=c<=4 and x>0 for (c,j),x in row.items())
    assert all(sum(total(row,c).values())==D for c in A)
    if n==126:assert all(c==-1 or c in Y[j] for c,j in row)
def coeffs(row):
    return {x:tuple(row.get((c,old[x,c]),0) for c in A) for x in X}
old={(x,c):Y.index(tuple(sorted((*x,c)))) for x in X for c in A}
@cache
def target(z):
    # Input histogram vector by direct enumeration of all five-subsets.
    y=[Counter(Y.index(w) for w in choose(tuple(sorted((*z,c))),5)) for c in A]
    n=comb(len(z)+1,5); common=y[0].copy()
    for r in y[1:]: common&=r
    joint={(-1,j):x for j,x in common.items()}
    for c,r in enumerate(y):
        for j,x in (r-common).items():joint[c,j]=x
    prep=sum(min(t) for t in coeffs(joint).values())
    return n,joint,prep
def observation(z,dist,rows,scale):
    n,joint,prep=target(tuple(sorted(z)))
    actual=lin(*[(m,rows[s])for s,m in dist.items()])
    assert sum(dist.values())==scale
    assert actual.keys()==joint.keys() and all(actual[key]*n==scale*D*x for key,x in joint.items())
    return n,prep
def loss6(w,b,p,q):
    # Six times 336 times deficit, following W Sect. 1.
    if len(set(w))==5:
        r=next(v for v in A if w.count(v)==2)
        if r==0:return 136 if b==0 else 24
        return (64 if w[-1] in (0,b) else 32) if b==r else 0
    if len(set(w))==4 and w.count(0)>=2:
        i=next(v for v in I if v not in w)
        return w.count(0)*(8*(p==i)+(16+2*(q==i) if b==0 else 7 if b==i else 8))
    return 0
def integer(x):
    assert x.denominator==1
    return x.numerator
def encode(rows):return [{key:integer(D*x)for key,x in row.items()} for row in rows]
def branch(rows,t,c):return lin(*[(x,rows[l])for l,x in law(t,c).items()])
def tv(r,s):
    return Q(sum(abs(t)for t in lin((1,r),(-1,s)).values()),2*D)
def decode(cost):
    data=read(f'unrestricted/slicebuild/smooth{cost}-187.json')
    axes=read(f'unrestricted/slicebuild/smooth{cost}-axes.json')
    assert data['k']==5
    a,b,c=data['layers'];assert list(map(len,(a,b,c)))==[126,179,187] and a==machine['layers'][0]
    layer=[[vector(r)for r in z]for z in (a,b,c)]+[[vector(r,'next_') for r in z]for z in (a,b)]
    dirs=[[{}for _ in range(187)]for _ in range(8)]
    for tag,l,u,j,*d in axes:
        assert tag==1 and 0<=l<187 and -1<=u<5 and 0<=j<126 and len(d)==8
        vals=list(map(Q,d));assert sum(vals[:4])==sum(vals[4:])==0
        for n,x in enumerate(vals):
            assert (u,j) not in dirs[n][l]
            dirs[n][l][u,j]=x
    return layer+dirs
machine=read('exact/data/machine179.json')
raw={i:decode(i) for i in [14,18]}
D=lcm(*(x.denominator for data in raw.values()for layer in data for r in layer for x in r.values()))
print('Integer unit',D)
cases={i:list(map(encode,data)) for i,data in raw.items()}
# Signed lambda and all histories. The first layer is the prescribed one.
A0,B0,C0,T0,T1,*_=cases[14]
mu={w+(b,):total(r,b) for w,r in zip(Y,T0,strict=True)for b in A}
signed=Counter()
for word in ['002234','001134','001124','001123','012341','012340']:
    r=mu[tuple(map(int,word))]
    q=Counter({s:integer(Q(t*672,D)) for s,t in r.items()})
    print(word, [(q[k],q[k+1],q[k+2])for k in K],q[75])
    for s,t in q.items():signed[s]+=(-1 if word=='012340' else 1)*t
assert sum(signed.values())==4*672 and min(signed.values())>=0
assert all((signed[k],signed[k+1],signed[k+2])==(0,92,30)for k in K)
for cost,(first,mid,ctr,U,T,*dirs) in cases.items():
    print('smooth',cost)
    for layer,trans,width in ((first,U,179),(mid,T,187)):
        for response,step in zip(layer,trans,strict=True):
            check(response);check(step,width)
            assert all(sum(law(response,c).values())==sum(law(step,c).values())for c in (-1,*A))
        assert {j for row in trans for c,j in row}==set(range(width))
    assert len({frozenset(r.items()) for r in ctr})==187
    for row in ctr:check(row)
    vertex={(p,q):[lin((1,r),(1,dirs[p-1][l]),(1,dirs[q+3][l])) for l,r in enumerate(ctr)]
            for p,q in corners}
    prep={w:[]for w in corners}
    for l,row in enumerate(ctr):
        minimizers={x:set(A) for x in X}
        for pair in corners:
            v=vertex[pair][l];check(v)
            vals=coeffs(v)
            for x,t in vals.items():
                m=min(t);minimizers[x]&={c for c in A if t[c]==m}
            prep[pair].append(sum(min(t)for t in vals.values()))
        assert all(minimizers.values())
    moved=[];L=[]
    for group in (dirs[:4],dirs[4:]):
        lengths={l:max(tv(total(s[l],c),total(t[l],c))for s,t in choose(group,2)for c in A)
                 for l in range(187)}
        moved.append({l for l,t in lengths.items()if t})
        L.append(max(lengths.values()))
    expected={166+5*k+j for j in (0,3,4)for k in range(4)}|{168,186}
    if cost==18:expected|={167+5*k for k in range(4)}
    assert moved==[expected,{166+5*k+j for j in (1,2)for k in range(4)}]
    assert len(moved[0]|moved[1])==21 and len(moved[0])==cost
    assert L==[Q(2,3),Q(1,50)if cost==18 else Q(3,118)]
    print('PASS 187 x 70 simultaneous minima, moves',list(map(sorted,moved)), 'TV',str(L[0]),str(L[1]))
    a=lin(*[(56*t,total(T[s],0)) for s,t in signed.items()])
    used={l:Q(a[l],D)for l in sorted(expected) if l in a}
    assert used.keys()=={168,186} and used[168]==9*used[186]
    print('PASS nonzero signed-history weights among p-movers',used)
    totals=Counter();count=0
    for j,w5 in enumerate(Y):
        observation(w5,{j:1},first,1)
        mult=factorial(5)//prod(factorial(w5.count(c))for c in A)
        for t in A:
            w=w5+(t,);obs=mu[w]
            observation(w,obs,mid,D)
            for b in A:
                z=lin(*[(weight,total(T[s],b))for s,weight in obs.items()])
                n,best=observation(w+(b,),z,ctr,D*D)
                assert n==56 and all(not lin(*[(x,r[l])for l,x in z.items()]) for r in dirs)
                for pair in corners:
                    actual=sum(x*prep[pair][l]for l,x in z.items())
                    amt=integer(Q(best*36*D**3-2016*actual,D**3))
                    assert amt==loss6(w,b,*pair)
                    totals[pair]+=amt*mult
                count+=1
    assert count==3150 and {Q(x,2016*5**7) for x in totals.values()}=={Q(48,15625)}
    print('PASS 6,7,8 joint skip/read laws. 3150 x 16 deficits and means.')
# Equality of entire branchwise responses, including skip/read decisions.
for x,y in zip(cases[14][:2]+[cases[14][3]],cases[18][:2]+[cases[18][3]]):assert x==y
for i,k in enumerate(K):
    own=167+5*i
    assert law(cases[18][4][k],0)=={own:integer(Q(25,41)*D)}
    for rows in cases.values():assert [(s,b)for s,row in enumerate(rows[4])for b,l in row if l==own]==[(k,0)]
for j in [2,*range(5,13)]:
    first,second=cases[14][j],cases[18][j]
    for s in range(179):
        for c in range(-1,5):
            assert branch(first,cases[14][4][s],c)==branch(second,cases[18][4][s],c)
print('PASS merger preserves 1074 full branch laws on barycentre and all affine axes')
# Direct symbolic evaluation with each skip/prep coordinate independent at each vertex.
for i in I:
    sums=[Counter()for _ in range(3)]
    def val(c,pair,u):
        a,b=pair;out=Counter()
        if a!=b and i not in (a,b):out['S',min(a,b),max(a,b),u]=1
        if c in pair:
            j=b if a==c else a
            assert j!=i;out['X',j,u]=1
            if c!=i:out['residual']=1-int(j==u)-int(c==j and i==u)
        return out
    for j,k,h in permutations([t for t in I if t!=i]):
        for n,(c,pairs,u,t) in enumerate(((i,[(i,j),(k,h)],j,k),(k,[(j,k),(k,h)],i,j),(k,[(k,k),(j,h)],j,i))):
            for pair in pairs:
                sums[n].update(val(c,pair,u));sums[n].subtract(val(c,pair,t))
    assert [r['residual'] for r in sums]==[0,6,6]
    assert lin((1,sums[0]),(1,sums[1]),(2,sums[2]))=={'residual':18}
print('PASS each D_i independently cancels all 24 nuisance variables. D_i=3.')
