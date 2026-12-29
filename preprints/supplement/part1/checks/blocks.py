"""Exact finite stress tests for Sections 2, 3 and 5. No LP machinery."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product,combinations_with_replacement
from collections import Counter
from math import comb,prod,ceil
if not __debug__: raise RuntimeError("Run with assertions enabled")

def add(c,a,b=1):
    return tuple(x+b*(i==a) for i,x in enumerate(c))

def counts(m,n):
    for w in combinations_with_replacement(range(m),n):
        yield tuple(w.count(j) for j in range(m))

@lru_cache(None)
def law(c,k):
    total=comb(sum(c),k)
    return {h: Q(prod(comb(a,b) for a,b in zip(c,h)),total) for h in counts(len(c),k) if all(a>=b for a,b in zip(c,h))}

def diff(rows):
    return 1-sum(min(row.get(h,0) for row in rows) for h in rows[0])

def prices(c,k):
    m=len(c)
    n=sum(c)
    r=diff([law(add(c,a),k) for a in range(m)])
    V=[{add(g,a):v for g,v in law(c,k-1).items()} for a in range(m)]
    p=Q(k,n+1)
    assert r==p*diff(V)
    assert (r==p)==(m>k or 0 in c)
    return r

@lru_cache(None)
def maximum(c,k,b):
    # Dynamic programming over every possible suffix, no stochastic inputs.
    if not b: return 0
    return prices(c,k)+max(maximum(add(c,a),k,b-1) for a in range(len(c)))

def block():
    nwords=ncounts=0
    for m in range(2,5):
        for k in range(1,6):
            C=k*k+m*comb(k,2)
            for t in range(k,9):
                for c in counts(m,t):
                    for b in range(1,5):
                        W=[law(add(c,a,b),k) for a in range(m)]
                        assert maximum(c,k,b)-diff(W)<=C*Q(b,t)**2
                        nwords+=m**b
                        ncounts+=1
    print("PASS block comparison for count vectors and lengths",ncounts,"suffixes",nwords)

def epoch():
    tested=0
    for k in range(2,11):
        for m in range(2,k+1):
            C=k*k+m*comb(k,2)
            alpha=Q(1,9*k**(k-1))
            J=ceil(2*C*(3*k-1)**2/alpha)
            n=4*J
            if (m,k)==(2,2):assert J==5400
            assert J>=k and n%J==0 and Q(C*(3*k-1)**2,J)<=alpha/2
            assert 1-Q(2*n,3*n-J)>=Q(1,4)
            # All positive h with h_x=1, endpoints of the test interval.
            for rest in counts(m-1,k-m):
                h=(1,)+tuple(1+j for j in rest)
                u=add(add(tuple(3*v for v in h),0,-2),1)
                assert min(u)>=1 and sum(u)==3*k-1
                for step in (0,n-1):
                    c=add(tuple(n*v for v in u),0,step)
                    cp=add(add(c,0,2*n),1,-2*n)
                    assert sum(c)==sum(cp)==(3*k-1)*n+step
                    def V(vec,a):
                        return Q(prod(comb(z,y) for z,y in zip(vec,add(h,a,-1))),
                                 comb(sum(vec),k-1))
                    vx=V(c,0)
                    assert 3*V(c,1)<=2*vx
                    assert vx>=Q(1,k**(k-1))
                    assert n*Q(k,sum(c)+1)*(vx-V(c,1))>=alpha
                    assert V(cp,0)==min(V(cp,a) for a in range(m))
                    tested+=1
    print("PASS epoch endpoint tests",tested)

def binary():
    checks=0
    for n in range(2,70):
        bound=0
        for D in range(n+1,4*n+1):
            b=D-n-1
            r=Q(max(n,b),comb(D,2))
            bound+=r-Q(b,comb(D,2))
            if D>=2*n:
                first=1-Q(comb(n,2),comb(D,2))-bound
                assert first==2*sum(Q(1,j) for j in range(n+1,2*n+1))-1-Q(comb(n,2),comb(D,2))
                if n==2 and D in [5,6]: assert first=={5:Q(1,15),6:Q(1,10)}[D]
                checks+=1
    print("PASS first-observation identity",checks)
block()
epoch()
binary()
