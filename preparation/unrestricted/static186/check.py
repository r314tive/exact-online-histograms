"""Static profile obstruction. Run python3 -IBS check.py.
Reconstruct the original exact system. No primal machine and no solver used.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import permutations, combinations
import runpy
if not __debug__:raise SystemExit('assertions required')
here=Path(__file__).resolve().parent
proof=runpy.run_path(str(here.parent/'refute180'/'step186'/'check186.py'))
for name in ('I A K B H E DD M N Pstar Qb R F S P sp L q y a n w U D by pure off star coord '
             'delta combine eq one good X30 rows rankmod FMN covered groups g0 V d '
             'footprint touch allpure base2 sel C').split():
    globals()[name]=proof[name]
def h(i):return K[i]+1,-1
def r(i,j):return K[i]+1,j
def e(i,j):return V(i,j)
def t(i):return {1:153,2:113,3:110,4:108}[i]
def massq(i):return combine((1,P(Qb[i],U[i])),(1,S(Qb[i],q[i])))
for i in I:
    assert h(i)in allpure
    assert sp(h(i))=={(-1,q[i]),(-2,U[i])}|{(-2,e(i,j))for j in I if i!=j}
    eq((1,P(Qb[i],U[i])),(1,P(h(i),U[i])),(-Q(112,23),one))
    eq((1,S(Qb[i],q[i])),(1,S(h(i),q[i])),(-Q(168,23),one))
    eq((1,{K[i]+1:1}),(-Q(224,23),one),
       *((-Q(41,46),P(M[j],e(i,j)))for j in I if j!=i))
    eq((1,{K[i]:1}),(-Q(336,41),one),
       *((-1,P(M[i],e(i,j)))for j in I if j!=i),
       *((-1,F(M[i],i,e(i,j)))for j in I if j!=i))
    for j in set(I)-{i}:
        eq((1,P(Qb[i],e(i,j))),(1,P(h(i),e(i,j))),(-Q(41,46),P(M[j],e(i,j))))
        eq((1,P(Qb[i],U[i])),(-1,S(r(i,j),y(j,i))),(-1,P(r(i,j),U[i])),(-Q(112,69),one),
           *((Q(15,46),P((K[i]+2,j),a(j,x)))for x in set(I)-{i,j}),
           *((-Q(5,46),P((t(i),j),a(j,x)))for x in set(I)-{i,j}))
        ab=K[i]+2,j
        assert ab in allpure and not touch(ab)
        for x in set(I)-{i,j}:
           eq((1,delta(ab,a(j,x))),(-1,delta(ab,n(j,i))),(-3,P(ab,a(j,x))))
print('PASS h and Q formulas, M row and h mass, all 12 local identities and 24 centre zeroes')
assert Q(41,46)*(Q(896,41)-Q(336,41)-3*Q(224,123))==Q(168,23)
assert 4*Q(224,23)+Q(41,46)*(4*(Q(896,41)-Q(336,41))-6*Q(224,123))==Q(1792,23)
assert 4*Q(280,23)+4*Q(168,23)==Q(1792,23)
print('PASS endpoint trace constants 672/23, 1792/23 and gap 112/69')
for i,j,k,l in permutations(I):
    eq((1,P((K[j],i),e(j,k))),(1,P((K[k],i),e(j,k))),(1,P(B(i),e(j,k))),(-Q(336,41),one))
    eq((1,S((K[j],i),q[j])),(1,S(B(i),q[j])),(-Q(336,41),one))
    assert not P((K[j],i),e(i,j)) and not P(B(i),e(i,j))
    assert touch((K[j],i))<=star[j] and (K[j],i)in allpure
    assert not touch((K[j]+2,i))
    eq((1,delta((K[j],i),e(i,j))),(1,S((K[j],i),q[j])))
    eq((1,delta(B(i),e(i,j))),(1,S(B(i),q[j])))
    eq((1,delta(H,e(i,j))),(-3,one))
    eq((1,P(H,e(i,j))),(-3,one))
for ab in allpure:
   assert any(touch(ab)<=star[i]for i in I)
for z in sel:
   dd=set(rows[z][1])&D
   if len(dd)>1:
       assert any(dd<=star[j]for j in I)
       assert not any(w(0,0,i,i,l)in rows[z][0]for i,l in permutations(I,2))
print('PASS the augmented star projection, every edge of H and all normalized rows L_i')
def graphcases():
   ed=list(combinations(I,2))
   survivors=[]
   for mask in range(64):
      off={e for b,e in enumerate(ed)if (mask>>b)&1}
      active={i for e in off for i in e}
      left=len(off)-len(active)
      if left<0:continue
      triangles=[set(t)for t in combinations(I,3)if set(combinations(t,2))<=off]
      for b in range(left+1):
         for bad in combinations(sorted(active),b):
           if any(len(t-set(bad))>=2 for t in triangles):continue
           if off:
              assert len(off)==4 and all(sum(i in e for e in off)==2 for i in I)
              assert not bad and not left
           survivors.append((tuple(sorted(off)),bad))
   assert len(survivors)==4
   print('PASS no broad external label: only all axes or the three squares',survivors)
graphcases()
