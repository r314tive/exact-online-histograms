"""Cross-check the moving-label lower bound by a 4-cycle.
Use the distinct integer elimination of refute180, not static191/lower.py.
Run in this directory with nice -n 15 python3 -IBS cycle.py.
"""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import hashlib, runpy
if not __debug__: raise RuntimeError('Assertions required')
audit = Path(__file__).resolve().parents[1] / 'refute180/audit.py'
print('integer elimination',hashlib.sha256(audit.read_bytes()).hexdigest())
env = runpy.run_path(str(audit))
A,I,K,groups,law,by,coord,F,eq,one,total,combine,U,V,T,M,N,P,R,B,m,r = [
    env[key] for key in ('A','I','K','groups','law','by','coord','F','eq','one','total','combine',
                         'U','V','T','M','N','Pstar','R','Qb','m','r')]
alpha,beta=Q(123,112),Q(69,56)
assert alpha*m==beta*r==2
def successor(i): return i%4+1
def deficit(i,b):
    # Histories with three zeroes, missing i. Both b=0 and b=successor(i)
    # miss a symbol after b. Therefore all reads are preparable given the past.
    z=tuple(sorted((0,0,0,*(t for t in I if t!=i),b)))
    (mu,)=[mu for (c,w,mu) in groups if (c,w)==(b,z)]
    assert law(z)[1]==35 and sum(t for _,t in mu)==672
    wt={(s,t):Q(x,112) for s,x in mu for t in (-1,b)
        if any(c>=0 for c,v in by.get((s,t),()))}
    assert wt==({M[i]:alpha,R[i]:beta} if b else {M[i]:alpha,N[i]:alpha,P[i]:beta})
    return combine(*((x,total(ab,0)) for ab,x in wt.items()))
witness={}
for i in I:
    j=successor(i)
    d0,d1=deficit(i,0),deficit(i,j)
    # q_i = d_0 - d_1 - 4. Check the two required variation identities
    # directly in the quotient by the affine system.
    qi=combine((1,d0),(-1,d1),(-4,one))
    eq((alpha,total(N[i],0)),(-4,one))
    eq((beta,total(P[i],0)),(-2,one),(-1,qi))
    k=j; l=successor(k); v=(0,0,0,k)
    eq((beta,F(P[i],k,v)),(-1,qi))
    eq((alpha,F(N[i],l,v)),(-alpha,F(N[i],k,v)),(-1,qi))
    witness['N',i]=(N[i],{(l,v),(k,v)})
    witness['P',i]=(P[i],{(k,v)})
    eq((alpha,total(M[i],i)),(2,one),(-1,d1))
    assert coord(M[i],i)=={V(i,t) for t in I if t!=i}
    assert coord(R[i],i)=={U[i]}
    eq((1,total(R[i],i)),(-r,one))
    eq((1,F(B[i],i,U[i])),(-3*r/4,one))
    for k in set(I)-{i}:
        v=V(i,k)
        eq((1,F(M[i],i,v)),(-1,F(M[k],k,v)))
        for ab in [R[i],B[i]]:
            eq((r,F(M[i],i,v)),(-m,F(ab,k,v)))
    witness['M',i]=(M[i],{(i,V(i,j))})
    witness['R',i]=(R[i],{(j,V(i,j))})
    witness['Q',i]=(B[i],{(j,V(i,j))})
print('PASS exact q variation via d_0 - d_successor - 4, two witnesses per i')
print('PASS degree, R cap and Q diagonal, all edge identities')
# Each witness is required to be positive on at least one of its listed cells
# somewhere in the family. B_i is explicitly chosen outside all labels sent to R_i.
# A common label would require all its active cells to be allowed on both branches
# and all inputs to have a common possible response at any parameter of activity.
def check_pairs(witness):
    assert len(witness)==20
    stats={}
    for u,v in combinations(sorted(witness),2):
        a,X=witness[u];b,Y=witness[v]
        assert X&by[a] and Y&by[b]
        if u[1]==v[1] and {u[0],v[0]}=={'Q','R'}:
            reason='outside R by construction'
        elif any(not (coord(a,c)&coord(b,c)) for c in A):
            reason='disjoint at an input'
        elif not X&by[b] or not Y&by[a]:
            reason='required positive cell forbidden'
        else:
            raise AssertionError((u,v))
        stats[reason]=stats.get(reason,0)+1
    assert sum(stats.values())==190
    return stats
print('PASS all 190 witness pairs on the standard cycle',check_pairs(witness))
# Two distinct p vertices suffice. The four edges of the complete bipartite
# graph separating the two centers from the other vertices all flip 0 <-> 1.
for h,l in combinations(I,2):
    u,v=sorted(set(I)-{h,l})
    cyc=[h,u,l,v]
    w=witness.copy()
    for i,j in zip(cyc,cyc[1:]+cyc[:1]):
        assert int(h in (i,j))+int(l in (i,j))==1
        w['M',i]=(M[i],{(i,V(i,j))})
        w['R',i]=(R[i],{(j,V(i,j))})
        w['Q',i]=(B[i],{(j,V(i,j))})
    print('PASS two centers',h,l,'cycle',cyc,'190 pairs',check_pairs(w))
