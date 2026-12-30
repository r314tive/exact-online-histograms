"""Direct integer cross-check of all q dependencies using the original LP/dual."""
from pathlib import Path
from itertools import permutations, combinations
from fractions import Fraction as Q
import hashlib, runpy
if not __debug__:raise SystemExit('enable assertions')
audit=Path(__file__).resolve().parents[2]/'refute180/audit.py'
print('integer elimination',hashlib.sha256(audit.read_bytes()).hexdigest())
env=runpy.run_path(str(audit))
A,I,K,groups,law,by,coord,F,eq,one,total,combine,U,V,T,M,N,P,R,B,m,r=[
    env[key] for key in ('A','I','K','groups','law','by','coord','F','eq','one','total','combine',
                         'U','V','T','M','N','Pstar','R','Qb','m','r')]
alpha,beta=Q(123,112),Q(69,56)
assert alpha*m==beta*r==2 and T=={(0,0,0,j) for j in I}
def d(i,b):
    z=tuple(sorted((0,0,0,*(t for t in I if t!=i),b)))
    (mu,)=[mu for (c,w,mu) in groups if (c,w)==(b,z)]
    assert law(z)[1]==35 and sum(t for _,t in mu)==672
    wt={(s,t):Q(x,112) for s,x in mu for t in (-1,b)
        if any(c>=0 for c,v in by.get((s,t),()))}
    assert wt==({M[i]:alpha,R[i]:beta} if b else {M[i]:alpha,N[i]:alpha,P[i]:beta})
    if b==0:
        for v in T:assert len({law(z)[0].get((c,v),0) for c in A})==1
    return combine(*((x,total(ab,0)) for ab,x in wt.items()))
q={i:combine((1,d(i,0)),(-1,d(i,i%4+1)),(-4,one)) for i in I}
eq(*((1,x) for x in q.values()),(-1,one))
print('PASS q_i = d(w_i,0)-d(w_i,k)-4, sum q_i=1')
z=(0,0,0,1,2,3,4)
(mu,)=[mu for (c,w,mu) in groups if (c,w)==(0,z)]
wt={(s,t):Q(x,112) for s,x in mu for t in (-1,0)
    if any(c>=0 and v in T for c,v in by.get((s,t),()))}
print('T weights on 001234 + b=0',wt)
assert wt=={N[i]:Q(41,56) for i in I}
for v in T: assert all(law(z)[0].get((c,v),0)==1 for c in A)
print('PASS only four N branches may use a free T, equally weighted, all demands 1')
for i in I:
    for c in A:
        assert not coord(M[i],c)&T
        assert (0,0,0,i) not in coord(N[i],c)
    assert coord(N[i],i)=={U[i]}
for i,j in permutations(I,2):
    v=(0,0,0,j)
    eq((beta,F(P[i],j,v)),(-1,q[i]))
    eq((beta,F(P[i],i,v)),(1,q[j]),(-1,one))
    eq((alpha,F(N[i],j,v)),(1,q[i]),(1,q[j]),(-1,one))
    for k in set(I)-{i,j}:
        assert v not in coord(P[i],k)
        eq((alpha,F(N[i],k,v)),(1,q[j]),(-1,one))
print('PASS all 12 ordered pairs i!=j, including 24 choices of third input')
for x,y in combinations([*N.values(),*P.values()],2):
    assert any(not (coord(x,c)&coord(y,c)) for c in A)
print('PASS 28 disjoint input witnesses on the 8 branches')
# Deterministic check that each selected T-support can never be shared with M,R,Q.
for i in I:
    assert all(not coord(ab,c)&T for ab in [M[i],R[i],B[i]] for c in A)
print('PASS the 8 movers forced by any q change are unavailable to M, R, Q')
