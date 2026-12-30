"""Finite premises for the MT marker argument. Run python3 -IBS check.py.
No optimizer, entropy search, floating point or supplied primal solution.
The inherited verifiers also restore the unsymmetrised law from the two input JSONs.
"""
from pathlib import Path
from itertools import permutations
from collections import defaultdict
import runpy

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
here=Path(__file__).resolve().parent
proof=runpy.run_path(str(here.parents[1]/'merge148'/'more'/'check183.py'))
earlier=runpy.run_path(str(here.parent/'more'/'plus184.py'))
for name in ('I A K B H E DD M N Pstar Qb R F S P sp L q y a n w U D by pure off star coord '
             'delta combine eq one good X30 rows rankmod FMN covered groups g0 V d '
             'footprint touch allpure base2 sel').split():
    globals()[name]=proof[name]
MT=proof['base']['MT']
assert allpure==earlier['allpure'] and len(allpure)==854

# MT branches corresponding to each ordered pair. Indices below refer to
# these restored branch variables, not to an extremal primal point.
print('MT, rows and columns 1..4', [r[1:]for r in MT[1:]])
mtreads=set()
for i,j in permutations(I,2):
    x,l=sorted(set(I)-{i,j})
    r=MT[i][j]
    terms=[(168,one),(41,S((r+1,j),y(i,j))),(41,P((r+1,j),U[j]))]
    for s,c in [(r,56),(r+1,41)]:
        M0=(s,-1)
        T0=(s,j)
        assert M0 in allpure and T0 in off and T0 not in base2
        mtreads.add(T0)
        assert footprint(M0)=={n(i,j),a(i,x),a(i,l)}
        assert coord(M0,-1)=={y(i,j)}
        eq((2,delta(M0,n(i,j))),(-1,delta(M0,a(i,x))),(-1,delta(M0,a(i,l))),
           (-6,P(M0,n(i,j))),(3,P(M0,a(i,x))),(3,P(M0,a(i,l))))
        terms.extend([(2*c,P(M0,n(i,j))),(-c,P(M0,a(i,x))),(-c,P(M0,a(i,l))),
                      (3*c,P(T0,n(i,j))),(-c,S(T0,y(i,0)))])
        assert S(T0,y(i,0))
        assert not touch(T0)
        assert all(not S(T0,y(t,u)) for t in set(I)-{i} for u in set(A)-{t})
        for bp in sorted(allpure):
            if not S(bp,y(i,0)):continue
            allowed={(-1,y(i,0))}|{(-2,n(i,t))for t in set(I)-{i}}
            assert sp(T0)&sp(bp)<=allowed,(T0,bp,sp(T0)&sp(bp))
    eq(*terms)
assert len(mtreads)==24 and mtreads.isdisjoint(base2|{H,*map(B,I)})
print('PASS 12 MT identities, 24 ordinary branches, all intersections with 854 pure branches')

# Only the existing 22 ordinary branches are used in the coefficient-rank
# calculation. MT-only witnesses are counted directly. Check the stars of
# the marks, including S_(i U_0), before applying Hall's theorem.
unif={(22,4),(75,-1)}
for i in I:
    forbid=unif|{H,*map(B,I)}|{E[t] for t in I if i!=t}|{DD[t] for t in I if i!=t}
    forbid|={L(t,u)for t,u in permutations(I,2)if i not in (t,u)}
    assert all(not S(ab,y(i,j))for ab in forbid for j in set(A)-{i})
    assert all(not(sp(E[i])&sp(ab))for ab in forbid)
for i,t in permutations(I,2):
    assert {u for u in I if any(S(L(i,t),y(u,j))for j in set(A)-{u})}=={i,t}
for i,x,k,l in permutations(I):
    eq((1,P(L(i,x),a(i,x))),(-2,one))
    assert not P(L(i,x),a(i,l))
    # Extra ordinary branches do not invalidate the R-count of check183.
    assert not any(S(ab,w(0,0,i,i,x))for ab in mtreads)
assert len(base2|mtreads|{H,*map(B,I)})==51
print('PASS 51 ordinary branches, distinct-index eligibility, uniform and R exclusions')

# Auxiliary coefficient rows for mixed labels, used also for a slack of
# two when h=3. The 251 aggregates still give the full rank of 125.
for z in sel:
    sy,py=rows[z]
    assert len(set(py)&D)<=1 or not any(w(0,0,i,i,x)in sy for i,x in permutations(I,2))
for i,j,k,l in permutations(I):
    assert (K[j],i)in allpure
    assert delta((K[j],i),V(i,j))=={u:-1 for u in S((K[j],i),q[j])}
    assert not any(S(ab,w(0,0,i,i,k))for ab in {*FMN,*E.values(),H,*map(B,I)})
    assert all(not S((K[j],t),w(0,0,i,i,k))for t in set(I)-{i,j})
    assert not S((K[i],j),w(0,0,i,i,k))
    assert coord((K[j],i),-1)<={q[j],w(0,0,i,i,k),w(0,0,i,i,l),y(i,j)}
    assert touch((K[j],i))<=star[j] and not touch((K[j]+2,i))
    assert all(not touch(ab)for ab in FMN)
    assert not P(B(i),V(i,j)) and not S(B(i),q[i])
    assert not P(B(j),V(i,j))
print('PASS kernel support of supplementary coefficient rows and pinned off-axis entries')

# A small arithmetic census needs no q,b or assumptions about overlap
# penalties beyond one distinct mark per active and each missed E.
def census():
    out=defaultdict(set)
    for k in range(1,5):
        for f in range(5-k):
            a=k+f
            for h in range(2,7):
                for z in range(7):
                    if h==2 and z<2+int(f==0):continue
                    for u in range(7):
                        n=6+z+min(a,3)+int(a==4 and f>=2)
                        if 150-k+h+u+23+n<=183:
                            out[h,z,u].add((k,f))
    assert dict(out)=={
      (2,2,0):{(3,1)},(2,3,0):{(4,0)},
      (3,0,0):{(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0)},
      (3,0,1):{(1,0),(2,0),(3,0),(3,1),(4,0)},
      (3,0,2):{(4,0)},(3,1,0):{(1,0),(2,0),(3,0),(3,1),(4,0)},
      (3,1,1):{(4,0)},(3,2,0):{(4,0)},
      (4,0,0):{(1,0),(2,0),(3,0),(3,1),(4,0)},
      (4,0,1):{(4,0)},(4,1,0):{(4,0)},(5,0,0):{(4,0)}}
    for key,vals in sorted(out.items()):print('h,z,u',key,'k,f',sorted(vals))
    print('PASS',sum(map(len,out.values())),'integer tuples, no h>=5 with z>0')
census()
print('PASS all finite premises of terminal-exact/terminal.tex; the rank and incidence arguments are analytic')
