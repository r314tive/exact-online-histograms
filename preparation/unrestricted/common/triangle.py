"""Audit the support and affine identities used in the triangle argument."""
from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
globals().update({k:v for k,v in runpy.run_path(str(here/'rows.py')).items() if not k.startswith('__')})
alpha=Q(123,112)
beta=Q(69,56)
gamma=Q(45,112)
def N(i):return K[i],0
def Pstar(i):return K[i]+1,0
def center(i):return K[i]+2,0
def Bset(i):return [(K[i]+d,0) for d in (3,4,5)]+[(W[i],0)]
def star(i):return {V(i,j) for j in notin(i)}
def supp(ab):return {v for c,v in sp[ab] if c==-2}&shared
def info(ab,c):return {v for t,v in sp[ab]if t==c}
exceptional={z for i in I for z in [M(i),N(i),*[R(i,c)for c in A]]}

for j,k in combinations(I,2):
    v=V(j,k)
    for i in [j,k]:
        z=center(i)
        assert z in pure
        assert sp[z]=={(-1,skip(i)),(-2,U[i])}|{(-2,v0)for v0 in star(i)}
    eq((alpha,P(N(j),v)),(alpha,P(N(k),v)),(alpha,F(M(j),j,v)),
       (gamma,P(center(j),v)),(gamma,P(center(k),v)),(-9,unit))
    eq((alpha,F(M(j),j,v)),(-alpha,F(N(j),k,v)))
print('PASS six auxiliary edge identities, pure supports and residual transfers')
for a in I:
    assert h(a)in pure
    for j,k in combinations(notin(a),2):
        v=V(j,k)
        y=word(j,*v)
        assert a in y and k not in y
        assert (-1,y)not in sp[h(a)] and (-2,v)not in sp[h(a)]
print('PASS all twelve triangle omissions')
