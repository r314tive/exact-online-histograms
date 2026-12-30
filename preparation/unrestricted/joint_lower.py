"""Verify the finite inputs of the terminal size argument from two JSON files."""
from pathlib import Path
from itertools import permutations, product
from fractions import Fraction as Q
import runpy
if not __debug__:
    raise SystemExit('enable assertions')
here = Path(__file__).resolve().parent
env = runpy.run_path(str(here / 'refute180' / 'tight' / 'check.py'))
for name in ('I A K B H E DD M N Pstar Qb R F S P sp L q y a n w U D by pure off star coord '
             'delta combine eq one good X30 rows rankmod FMN covered groups g0 V d').split():
    globals()[name]=env[name]

def footprint(ab):
    skip, prepared = coord(ab,-1), coord(ab,-2)
    return (prepared | {u[:t] + u[t+1:] for u in skip for t in range(5)}) & X30

def touch(ab):
    return footprint(ab) & D

graph = {(s,t) for b,z,mu in g0 if z in good for s,u in mu for t in (b,-1) if (s,t) in by}
assert len(graph)==790 and graph<=covered and len(covered)==846 and len(good)==275
assert sum(z in good for b,z,mu in g0)==775
assert sum(z in good for b,z,mu in groups)==815
assert len(FMN-graph)==12
assert len({(s,t) for b,z,mu in groups if z in good for s,u in mu for t in (b,-1) if (s,t) in by})==858
assert {z for b,z,mu in g0 if z in good}==good
extra = {ab for ab in pure-covered if touch(ab)}
assert len(extra)==8 and extra=={(K[i]+1,-1) for i in I}|{(K[i]+2,0) for i in I}
allpure=covered|extra
print('additional branches with edge coordinates',sorted(extra))
for j in I:
    for ab in allpure:
        if q[j] in coord(ab,-1):
            assert not any(q[k] in coord(ab,-1) for k in set(I)-{j})
            assert touch(ab)<=star[j]
    for i,k in permutations(set(I)-{j},2):
        bad=w(0,0,i,i,k)
        pair={q[j],bad}
        can={ab for ab in allpure-graph if pair<=coord(ab,-1)}
        assert can<={(K[j],i)},(i,j,k,can)
        assert not any(pair<=coord(ab,-1) for ab in FMN)
        assert rankmod(s for z,(s,p) in rows.items() if z in good and not pair<=set(s))==125
for i in I:
    assert not footprint(B(i))-D
    eq(*((41,S(B(i),q[j])) for j in I if j!=i),
       *((41,P(B(i),d(i,j))) for j in I if j!=i),
       (41,{K[i]:1}),(-1568,one))
    for j in set(I)-{i}:
        assert (K[i],j) in allpure and (K[i]+1,-1) in allpure
        assert footprint((K[j],i))-D=={n(i,j)}|{a(i,l) for l in set(I)-{i,j}}
        assert touch((K[j],i))<=star[j]
for i,j,k,l in permutations(I):
    # The intersections test the unprojected support, before any choice of labels.
    for ab in allpure:
        if (-1,y(i,j)) in by[ab]:
            allowed={(-1,y(i,j)),(-2,U[j]),(-2,a(i,k)),(-2,n(i,j))}
            assert sp(L(i,k))&by[ab]<=allowed
    for ab in (L(i,k),E[i],DD[i],(75,-1),(22,4)):
        assert not touch(ab)
    assert w(0,0,l,l,j) not in coord(B(i),-1)
print('PASS 775 eligible groups, 790 branches and 12 extra FMN witnesses')
print('PASS enlarged selection',len(allpure),'branches, 24 ranks, skip sums, label supports')
