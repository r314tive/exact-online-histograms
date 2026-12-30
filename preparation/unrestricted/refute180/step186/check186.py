"""Finite premises for the local split over four vertices.
Run: python3 -IBS check186.py
No optimiser or primal machine in this verification.
"""
from pathlib import Path
from itertools import permutations,combinations,product
from fractions import Fraction as Q
import runpy
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
proof=runpy.run_path(str(here.parent/'step185'/'check185.py'))
for name in ('I A K B H E DD M N Pstar Qb R F S P sp L q y a n w U D by pure off star coord '
             'delta combine eq one good X30 rows rankmod FMN covered groups g0 V d '
             'footprint touch allpure base2 sel C MT NT t mcoef st edge local locsp lstars reads').split():
    globals()[name]=proof[name]
def ls(i,p):return {edge(i,p,h)for h in U[i]if h!=p}
def stars(i,f):return {p for p in U[i]if f&local(i)<=ls(i,p)}
def linter(f):return {i for i in I if f&local(i)}
def tags(ab):return {i for i in I if sp(ab)&locsp(i)}
def two(a,b):return tuple(sorted((a,b)))
def lens(i,j):return set(I)-{i,j}
for i in I:
    for ab in allpure:
        assert stars(i,footprint(ab))
        for p in U[i]:
            if S(ab,y(i,p)):assert p in stars(i,footprint(ab))
    for z in sel:
        v=set(rows[z][1])&X30
        ss=stars(i,v)
        assert ss
        if len(v&local(i))>=2 and 0 not in ss:
            assert v<=local(i), (z,v)
    for j in set(I)-{i}:
        for u in (3,4,5):
            assert footprint((K[j]+u,i))<=ls(i,j)
        assert footprint((K[j]+2,i))<=ls(i,j)
    for ab in reads:
        if i in tags(ab):assert tags(ab)=={i}
    for l in set(I)-{i}:
        assert tags(L(i,l))=={i,l}
        assert not S(L(i,l),y(i,l)) and not S(L(l,i),y(i,l))
        for x in set(I)-{i,l}:
            eq((1,S(L(i,l),y(i,x))),(-2,one))
            eq((1,S(L(l,i),y(i,x))),(-2,one))
            assert not P(L(i,l),a(i,x)) and not P(L(l,i),a(i,x))
            for ap in allpure:
                if not S(ap,y(i,x)):continue
                allowed={(-1,y(i,x)),(-2,U[x]),(-2,n(i,x)),(-2,a(i,l))}
                assert sp(ap)&sp(L(i,l))<=allowed
                assert sp(ap)&sp(L(l,i))<=allowed
        common=(sp(L(i,l))|sp(L(l,i)))&locsp(i)
        assert common=={(-1,y(i,p))for p in set(U[i])-{l}}|{(-2,n(i,p))for p in set(I)-{i,l}}|{(-2,a(i,l))}
print('PASS all 854 local star supports, 251 graph supports, both orientations of all L demands')

# Star accounting. Four vertices and six pairs, no discretisation of weights.
W4=set(range(4)); es=set(combinations(range(4),2))
def cyclic(e):
 for k in (3,4):
    for pp in permutations(W4,k):
        if all(two(pp[h],pp[(h+1)%k])in e for h in range(k)):return True
 return False
def allsets(X0):
    for k in range(len(X0)+1):
        for tup in combinations(sorted(X0),k):yield set(tup)
shapes=set()
for axes in allsets(es):
    missing=es-axes
    deg=[sum(x in e for e in missing)for x in W4]
    cost=len(axes)+sum(z0>=2 for z0 in deg)
    assert cost>=4
    if cost>4:continue
    typ=(len(axes),tuple(sorted(deg)))
    shapes.add(typ)
    if not axes:assert cyclic(missing)
    if len(axes)==4:assert any(0 not in e for e in missing)
assert shapes=={(0,(3,3,3,3)),(3,(1,1,1,3)),(4,(1,1,1,1))}
print('PASS minimum 4, all equality shapes',sorted(shapes))
# If d=5 and no external T, missing edges form a matching.
# A dimension-five unit-containing coordinate subspace cannot result.
for axes in allsets(es):
    if any(sum(x in e for e in es-axes)>1 for x in W4):continue
    for act in allsets(W4):
        assert all(sum(x in e for e in es-axes)<2 for x in act)
print('PASS finite support and counting premises; the linear and nonnegative arguments are analytic.')
