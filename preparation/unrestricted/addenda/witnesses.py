"""Ranges, separating rows and sharp finite witnesses for the transition price.

The real-parameter upper bounds also use the proof in the paper.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations as choose, product
import runpy
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'prices.py'))
I,pts,m,table,problem,price,width,X,implement=(
    env[k] for k in ('I','pts','m','table','problem','price','width','X','implement'))

def coeff(i,j,h):
    return [m(pts[h,n][2],i,j) for n in I]

def bounds():
    for key,expected in {
            (4,1):[(10,14),(4,8),(14,18),(0,4)],
            (4,2):[(10,16),(6,12),(0,6),(0,6)],
            (4,3):[(0,2),(10,12),(6,8),(12,14)],
            (3,4):[(16,18),(6,8),(6,8),(0,2)],
            (1,4):[(0,4),(10,14),(0,4),(10,14)],
            (3,2):[(0,8),(0,8),(2,10),(10,18)],
            (2,4):[(2,8),(2,8),(12,18),(8,14)]
            }.items():
        ranges=[(min(coeff(*key,h)),max(coeff(*key,h))) for h in I]
        assert ranges==expected
        print('PASS m',*key,expected)
    for h,n,j in product(I,repeat=3):
        assert sum(coeff(i,j,h)[n-1] for i in I if i!=j)==24
    assert coeff(4,3,2)==[12,10,10,10] and coeff(1,3,2)[0]==2
    assert min(coeff(1,3,4))==4
    assert coeff(2,4,2)==[8,2,2,6] and coeff(2,4,4)==[14,8,8,12]
    assert coeff(3,2,2)[0]==4 and coeff(3,4,4)[1:3]==[2,2]
    print('PASS exposed equality faces and row sums')

def unit(i):
    return tuple(F(int(j==i)) for j in I)
def solve(A,y):
    # All entries are rational. This verifies the rank as well as a witness.
    v=[list(row)+[F(t)] for row,t in zip(A,y,strict=True)]
    assert len(v)==6
    for j in range(6):
        k=next(i for i in range(j,6) if v[i][j])
        v[k],v[j]=v[j],v[k]
        v[j]=[x/v[j][j] for x in v[j]]
        for k in range(6):
            if k!=j:
                v[k]=[x-v[k][j]*z for x,z in zip(v[k],v[j],strict=True)]
    sol=tuple(row[-1] for row in v)
    assert all(sum(x*t for x,t in zip(row,sol,strict=True))==b for row,b in zip(A,y,strict=True))
    return sol
def interior():
    ref=(F(1,4),)*4
    dirs=[]
    for inactive in I:
        A=[]
        for j in I:
            if j==inactive:continue
            for i in [h for h in I if h!=j][:2]:
                A.append([m(pts[h,n][2],i,j)-m(pts[4,4][2],i,j)
                          for h,n in [(1,4),(2,4),(3,4),(4,1),(4,2),(4,3)]])
        a=solve(A,[1,-1,0,0,0,0])
        if inactive!=1:
            dirs.append(tuple(y+(-sum(y),) for y in (a[:3],a[3:])))
    R=max(abs(x) for pair in dirs for y in pair for x in y)
    profiles=[(ref,ref)]+[tuple(tuple(F(1,4)+x/(8*R) for x in y)
                                  for y in pair) for pair in dirs]
    assert all(min(y)>0 and sum(y)==1 for pair in profiles for y in pair)
    rows=[table(*v) for v in profiles]
    assert problem(rows)['N0']==195
    for j in I:
        s=problem(rows[:j-1]+rows[j:])
        assert s['N0']==194 and s['d']==set(I)-{j}
    print('PASS four interior points, every deletion loses one row',
          [[','.join(map(str,y)) for y in pair] for pair in profiles])
def tests(points,b,drop):
    rows=[table(*v) for v in points]
    s=problem(rows)
    assert s['b']==b and s['N0']==195
    if len(points)==5:assert s['forced']=={1,2,4}
    for size in range(1,len(rows)):
        for subset in choose(rows,size):
            t=problem(subset)
            assert t['b']<b and width(t,b-1)==190
            if size+1==len(rows):assert t['b']==drop
    assert width(s,b-1)==191 and width(s,b)==190
    for r in range(b+1):implement(rows,s,r)
    print('PASS',len(points),'points',price(s),'all deletions b =',drop)
if __name__=='__main__':
    bounds()
    interior()
    t=F(1,4)
    tests([(unit(3),x) for x in (unit(4),(0,0,t,1-t),unit(3))],7,6)
    tests([(unit(1),unit(1)),(unit(2),unit(1)),(unit(3),unit(2)),
           (unit(3),(0,1-t,t,0)),(unit(4),unit(3))],10,9)
