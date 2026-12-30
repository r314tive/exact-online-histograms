"""No permutation/extra-boundary filters, root counting, polynomial division or subdivision."""
from math import comb, factorial, gcd, prod
from itertools import combinations, permutations
from functools import lru_cache

@lru_cache(None)
def cardinal(A,u,v):
    # Coefficients of D! (1+s)^D F_A((u+sv)/(1+s)).
    p=[factorial(D)//prod(factorial(i) for i in A)]
    for n,x,y in zip(A,u,v):
        for j in range(n):
            p=[(x-j)*a+(y-j)*b for a,b in zip(p+[0],[0]+p)]
    return p

def lines(A,B,C):
    # On a root line of C, an integral fixed coordinate < A_j or < B_j makes A or B zero.
    for j in range(3):
        for t in range(max(A[j],B[j]),C[j]):
            X=[(t,x,D-t-x) for x in range(-1,D-t+2)]
            X=[v[-j:]+v[:-j] for v in X]
            for u,v in zip(X,X[1:]):
                yield cardinal(A,u,v),cardinal(B,u,v)

def excludes(rows,p,q):
    for a,b in rows:
        h=[q*y-p*x for x,y in zip(a,b)]
        if (a[0] and not h[0]) or (a[-1] and not h[-1]):return False
        if not any(h) or min(h)<0<max(h):return False
    return True

def orbit(S):
    return min(tuple(sorted(tuple(x[i] for i in p) for x in S)) for p in permutations(range(3)))

assert __debug__
ratios=sorted(((p,q) for q in range(1,9) for p in range(-8,9) if p and gcd(p,q)==1),key=lambda t:(max(abs(t[0]),t[1]),t))
for D in (4,5,6,8):
    V=[(i,j,D-i-j) for i in range(D+1) for j in range(D-i+1)]
    common=edges=0
    rem=[]
    witnesses=set()
    for S in combinations(V,3):
        if any(all(v) for v in zip(*S)):
            common+=1
            continue
        rows=[list(lines(S[i-2],S[i-1],S[i])) for i in range(3)]
        w=next((r for r in ratios if any(excludes(L,*r) for L in rows)),None)
        if w is None:
            rem.append(S)
        else:
            witnesses.add(w)
            edges+=1
    print(D,'total',comb(len(V),3),'common',common,'edges',edges,'residual',len(rem),'ratios',sorted(witnesses))
    assert common+edges+len(rem)==comb(comb(D+2,2),3)
    resid=sorted(set(map(orbit,rem)))
    assert not resid if D!=8 else resid==[((0,0,8),(0,7,1),(7,1,0)),((0,1,7),(1,7,0),(7,0,1))]
    print('remaining',resid)
