"""Finite equalities and support checks for the 148-label obstruction."""
from pathlib import Path
import runpy
if not __debug__:
    raise SystemExit('enable assertions')
source=Path(__file__).resolve().parent.parent/'refute180'/'audit.py'
env=runpy.run_path(str(source))
for key in ('A','I','Q','U','K','R','B','H','N','Pstar','Qb','M','by','pure','exc','off','base','S','P','F','q','one',
            'word','w','d','V','D','T','delta','coord','combine','eq','permutations','diagonals','r','X'):
    if key in env:globals()[key]=env[key]
def partner(i,l):return K[i]+1,l
def kdev(i):return combine((1,{K[i]:1}),(-Q(896,41),one))
def gap(i,l,j):
    b=partner(i,l);z=d(l,j)
    # The only skip answers on this branch contributing to Delta_z.
    skip=w(0,0,l,l,j)
    assert {q[i],skip}=={y for y in coord(b,-1)if any(y[:k]+y[k+1:]==z for k in range(5))}
    x=combine((1,delta(b,z)),(1,S(b,q[i])))
    assert x==combine((3,P(b,z)),(-2,S(b,skip)))
    return x
def test(i,l,j,k):
    b=partner(i,l)
    # This alternative branch can be used in the count of 19 exceptional labels.
    for c in A:
        assert coord(b,c)==coord(R[i],c)
        for t in coord(b,c):eq((1,F(b,c,t)),(-1,F(R[i],c,t)))
    assert coord(b,i)=={U[i]} and diagonals(b)=={i} and A not in coord(b,-1)
    assert U[0]not in coord(b,0)
    assert b in exc and not coord(b,i)&T
    eq((1,F(b,i,U[i])),(-r,one))
    # Each gap witness carries a skip unavailable on M, N, P*, Q, H, all B,
    # and all R branches with second index different from l.
    y=w(0,0,l,l,j)
    for ab in {*M.values(),*N.values(),*Pstar.values(),*Qb.values(),H,*(B(u)for u in I)}:
        assert y not in coord(ab,-1)
    for u,v in permutations(I,2):
        if v!=l:assert y not in coord(partner(u,v),-1)
    # Auxiliary terms of the identity vanish when the crossed pure projections vanish.
    aux=[]
    for a,b0 in ((j,k),(k,j)):
        for t,ab,z in [(138,(K[i]+1,-1),d(l,a)),(123,(K[i],l),d(l,a)),
                       (-82,(K[b0],l),d(l,a)),(328,(K[b0],l),d(i,a))]:
            assert ab in pure and z in {d(i,j),d(i,k),d(l,j),d(l,k)}
            aux.append((t,delta(ab,z)))
    eq((230,gap(i,l,j)),(230,gap(i,l,k)),
       (276,P(b,d(j,k))),(246,P(B(l),d(i,l))),
       (276,P(Qb[i],U[i])),(369,P(M[l],d(j,k))),(672,one),
       (-123,kdev(l)),(-369,kdev(j)),(-369,kdev(k)),*aux)
    # If G is supported only at l in row i and the sole g equals one,
    # B_i cannot have the value forced at the opposite edge.
    assert delta(B(i),d(i,l))==combine((3,P(B(i),d(i,l))),(-1,S(B(i),q[j])),(-1,S(B(i),q[k])))
for ijkl in permutations(I):test(*ijkl)
print('PASS all 24 obstruction identities before fixing k or imposing the pure zeroes')
print('PASS supports, all R alternatives, multiplicities and disjointness for the four new labels')
