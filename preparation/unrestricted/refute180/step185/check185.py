"""Finite premises for the four-star proof of N >= 185 + eta.
Python 3.11+, no packages, no primal witness, no search over real parameters.
Run with: python3 -IBS check185.py
"""
from itertools import permutations, combinations
from pathlib import Path
from fractions import Fraction as Q
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")
here=Path(__file__).resolve().parent
proof=runpy.run_path(str(here.parents[1]/'merge148'/'more'/'check183.py'))
for name in ('I A K B H E DD M N Pstar Qb R F S P sp L q y a n w U D by pure off star coord '
             'delta combine eq one good X30 rows rankmod FMN covered groups g0 V d '
             'footprint touch allpure base2 sel C').split():
    globals()[name]=proof[name]
MT=proof['base']['MT']
NT=proof['base']['NT']
assert len(allpure)==854 and len(sel)==251
def edge(i,p,h):
    assert i in I and p in A and h in A and len({i,p,h})==3
    return w(i,*(set(A)-{p,h}))
def t(i,p,e):
    return (NT[i][e] if p==0 else MT[i][p]+e,p)
def mbranch(i,p,e):return (t(i,p,e)[0],-1)
def mcoef(i,p,v):
    return combine((56,delta(mbranch(i,p,0),v)),(41,delta(mbranch(i,p,1),v)))
def st(i,p):
    return combine((56,S(t(i,p,0),y(i,p))),(41,S(t(i,p,1),y(i,p))))
def local(i):
    return {edge(i,p,h)for p,h in combinations(U[i],2)}
def skips(i):return {y(i,p)for p in U[i]}
def locsp(i):
    return {(-1,v)for v in skips(i)}|{(-2,v)for v in local(i)}
def lstars(i):
    return {p:{(-1,y(i,p))}|{(-2,edge(i,p,h))for h in U[i]if h!=p} for p in U[i]}

reads={t(i,p,e)for i in I for p in U[i]for e in (0,1)}
assert len(reads)==32 and reads<=off and reads.isdisjoint(base2|{H,*map(B,I)})
assert len(base2|{H,*map(B,I)}|reads)==59
assert all(not touch(ab)for ab in reads)
assert all(sp(ab).isdisjoint(locsp(i))for i in I for ab in {*map(B,I),H})
assert set().union(*(local(i)for i in I))==X30-D
assert all(locsp(i).isdisjoint(locsp(j))for i,j in combinations(I,2))
for i in I:
    assert sp(E[i])==sp(DD[i])==locsp(i)
    for v in local(i):eq((1,delta(E[i],v)),(-3,one))
    for j in set(I)-{i}:
        assert edge(i,0,j)==n(i,j)
        h,r=set(I)-{i,j}
        assert edge(i,h,r)==a(i,j)
    for p in U[i]:
        for e in (0,1):
            ab=t(i,p,e)
            mb=mbranch(i,p,e)
            assert mb in FMN and mb in allpure
            assert footprint(mb)=={edge(i,p,h)for h in U[i]if h!=p}
            assert coord(mb,-1)=={y(i,p)}
            assert coord(ab,-1)<=skips(i)|{A}
            assert coord(ab,-2)<=local(i)|{U[p]}
            assert all(not sp(ab)&locsp(j)for j in I if i!=j)
            assert not any(S(ab,w(0,0,x,x,l)) for x,l in permutations(I,2))
        t0,t1=t(i,p,0),t(i,p,1)
        assert not S(t0,y(i,p))
        # The free projection is a fixed multiple of the second uniform row.
        eq((56,S(t0,A)),(41,S(t1,A)),(-896,one))
        for c in A:
            for j in A:
                eq((56,F(t0,c,U[j])),(41,F(t1,c,U[j])),(-224*(c!=j),one))
        # In the SP projection the weighted rows cancel on all six edges.
        for v in local(i):
            eq((1,mcoef(i,p,v)),(56,delta(t0,v)),(41,delta(t1,v)))
        for h in set(U[i])-{p}:
            eq((56,S(t0,y(i,h))),(41,S(t1,y(i,h))),(-336,one))
            v=edge(i,p,h)
            eq((168,P(t0,v)),(123,P(t1,v)),(-336,one),(-1,st(i,p)),(1,mcoef(i,p,v)))
            r,s=sorted(set(U[i])-{p,h})
            # Pair sum at p is >=168+5s_p. The two remaining terms are nonnegative.
            eq((1,mcoef(i,p,edge(i,p,r))),(1,mcoef(i,p,edge(i,p,s))),
               (-168,one),(-5,st(i,p)),(-123,P(t1,U[p])),(-123,P((t1[0],h),v)))
print('PASS 59 branches including 32 reads T, 16 free identities, 96 cancellations, 48 star inequalities and 48 preparation budgets')

count=0
for i in I:
    for ab in {E[i]}|{t(i,p,e)for p in U[i]for e in (0,1)}:
        for ap in allpure:
            cap=locsp(i)&sp(ab)&sp(ap)
            if not cap:continue
            count+=1
            assert any(cap<=lstar for lstar in lstars(i).values()),(i,ab,ap,cap)
    for j,x,l in permutations(set(I)-{i}):
        eq((1,S(L(i,l),y(i,j))),(-2,one))
        for ap in allpure:
            if not S(ap,y(i,j)):continue
            cap=sp(ap)&sp(L(i,l))
            assert cap<={(-1,y(i,j)),(-2,U[j]),(-2,n(i,j)),(-2,a(i,l))}
        # The triangle shadow of a rank-four block.
        shadow=local(i)-{v for c,v in lstars(i)[x] if c==-2}
        assert shadow=={n(i,j),n(i,l),a(i,x)}
        assert a(i,x)==edge(i,j,l)
print('PASS',count,'nonempty local intersections are contained in a single star; 24 ordered L checks')

# Verification of the rules used to split projected edges after deleting
# any subset of local blocks. On selected graph rows, multiple physical
# edges imply no local coordinates at all.
for z in sel:
    sy,py=rows[z]
    v=set(py)&X30
    if len(v&D)>=2:
        assert v<=D
        assert not any(w(0,0,i,i,l)in sy for i,l in permutations(I,2))
    else:assert not set(sy)&set(q.values())
for i,j,x,l in permutations(I):
    ab=(K[j],i)
    assert footprint(ab)-D=={n(i,j),a(i,x),a(i,l)}
    assert footprint((K[j]+2,i))<={n(i,j),a(i,x),a(i,l)}
    assert not touch((K[j]+2,i))
    assert touch(ab)<=star[j]
    assert coord(ab,-1)<={y(i,j),q[j],w(0,0,i,i,x),w(0,0,i,i,l)}
    assert delta(ab,V(i,j))=={u:-1 for u in S(ab,q[j])}
    assert not S(B(i),q[i]) and not P(B(i),V(i,j))
    assert not S(B(j),q[j]) and not P(B(j),V(i,j))
    assert not any(S(b,w(0,0,i,i,l))for b in {*FMN,H,*map(B,I)})
    assert all(not S((K[j],r),w(0,0,i,i,l)) for r in set(I)-{i,j})
for ab in allpure:
    assert any(touch(ab)<=star[j]for j in I)
    for j in I:
        if S(ab,q[j]):assert touch(ab)<=star[j] and set(q.values())&coord(ab,-1)=={q[j]}
print('PASS 251 graph supports, all split rules and pinned C entries')
print('PASS finite premises for N >= 185 + eta. Dimension and sign arguments are analytic.')
