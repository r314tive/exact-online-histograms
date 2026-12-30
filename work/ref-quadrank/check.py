"""Verify systems.jsonl independently of the search and of the census."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from math import gcd
import json

def dot(a,b):
    assert len(a)==len(b)
    return sum(x*y for x,y in zip(a,b))

def quad(q,p):
    return dot(q,[a*b for a,b in CR(p,2)])

def grad(q,p):
    z=[0]*len(p)
    for c,(i,j) in zip(q,CR(range(len(p)),2)):
        z[i]+=c*p[j]
        z[j]+=c*p[i]
    return z

def normal(x):
    d=gcd(*x)
    if not d: return None
    if next(u for u in x if u)<0: d=-d
    return tuple(i//d for i in x)

def factor(q,B):
    axes={normal(grad(q,p)) for p in B}-{None}
    assert len(axes)==2
    a,b=sorted(axes)
    p=[a[i]*b[j]+(a[j]*b[i] if i!=j else 0) for i,j in CR(range(len(a)),2)]
    assert normal(q)==normal(p)
    return a,b

def det(M):
    if len(M)==2:
        return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return sum((-1)**i*a*det([p[:i]+p[i+1:] for p in M[1:]]) for i,a in enumerate(M[0]) if a)

def cross(L):
    n=len(L)+1
    w=tuple((-1)**i*det([p[:i]+p[i+1:] for p in L]) for i in range(n))
    assert any(w) and all(dot(p,w)==0 for p in L)
    return w

def split(B,Q,ambient=True):
    axes=[factor(q,B) for q in Q]
    targets={normal(p) for p in B}
    found=set()
    for L in product(*axes):
        w=normal(cross(L))
        if w in targets:
            found.add(w)
        else:
            assert ambient
            s=sum(w)
            assert s==0 or any((3*u+s)*s<0 for u in w)
    assert targets==found

def restriction(q,W):
    return tuple(quad(q,u) if i==j else dot(grad(q,u),W[j])
                 for i,u in enumerate(W) for j in range(i,len(W)))

def parallel(B,Q):
    # Find the hyperplane of the eight nodes and verify the three restricted
    # forms directly as products in a four-dimensional linear coordinate system.
    h,eta=sorted(factor(Q[0],B),key=lambda a:-sum(dot(a,p)==0 for p in B))
    A=[p for p in B if dot(h,p)==0]
    assert len(A)==8
    j=next(i for i,c in enumerate(h) if c)
    W=[tuple(h[j]*(l==i)-h[i]*(l==j) for l in range(5)) for i in range(5) if i!=j]
    cA=[p[:j]+p[j+1:] for p in A]
    split(cA,[restriction(q,W) for q in Q[1:]],False)
    # On eta=0 each factor leaves an affine plane through one external point.
    # Solve the linear part in two free original coordinates. Bound all
    # coefficients in the quadratic remainder after this inversion.
    margins=[]
    for f in factor(Q[1],B):
        a,=[p for p in B if dot(h,p) and dot(f,p)==0]
        assert dot(eta,a)==0
        L=[(1,)*5,eta,f]
        for j,k in C(range(5),2):
            proj=[tuple(int(i==t) for i in range(5)) for t in (j,k)]
            if det(L+proj): break
        else: raise AssertionError('not a plane')
        w1,w2=cross(L+[proj[1]]),cross(L+[proj[0]])
        W=[[F(t,w1[j]) for t in w1],[F(t,w2[k]) for t in w2]]
        D=[[dot(grad(q,a),w) for w in W] for q in Q[2:]]
        R=[restriction(q,W) for q in Q[2:]]
        ((u,v),(x,y))=D
        assert det(D)
        inv=((y,-v),(-x,u))
        Cmax=max(sum(abs(dot(row,c)/det(D)) for c in zip(*R)) for row in inv)
        assert 7*Cmax<1
        margins.append(7*Cmax)
    return max(margins)

def pentagon(B,Q):
    o=(0,3,2,1,4)
    E=[tuple(sorted((o[i],o[(i+1)%5]))) for i in range(5)]
    cells=list(CR(range(5),2))
    assert all(all(p[i]*p[j]==0 for i,j in E) and dot(p,p)==5 for p in B)
    expect=[[c[E.index(w)] if w in E else 0 for w in cells] for c in
            ((2,1,-3,0,0),(-1,0,3,3,0),(1,0,-2,0,1))]
    expect.append([4 if i==j else -10 for i,j in cells])
    assert Q==expect
    r=((3,0),(-6,9),(0,3),(1,-3),(-3,6))
    assert all(det([a,b]) for a,b in C(r,2))
    for k in range(4):
        assert sum(r[i][a]*r[(i+2)%5][b]*r[(i+4)%5][c]
                   for i in range(5) for a,b,c in product(range(2),repeat=3) if a+b+c==k)==0

counts=Counter()
seen=set()
margins=[]
for n,line in enumerate(open('systems.jsonl'),1):
    B,Q,mode=json.loads(line)
    assert len(B)==len({tuple(p) for p in B})==10
    assert all(len(p)==5 and sum(p)==3 and min(p)>=0 for p in B)
    assert len(Q)==4 and all(len(q)==15 and all(quad(q,p)==0 for p in B) for q in Q)
    assert all(type(u) is int for row in B+Q for u in row)
    # Independent rank check by exact rational row reduction.
    piv={}
    for p in B:
        t=[F(a*b) for a,b in CR(p,2)]
        for j in range(len(t)):
            if not t[j]: continue
            if j in piv:
                t=[a-t[j]*b for a,b in zip(t,piv[j])]
            else:
                piv[j]=[a/t[j] for a in t]
                break
    assert len(piv)==9
    key=min(tuple(sorted(tuple(p[i] for i in g) for p in B)) for g in permutations(range(5)))
    assert key not in seen
    seen.add(key)
    counts[mode]+=1
    if mode=='split':
        split(B,Q)
    elif mode=='parallel':
        margin=parallel(B,Q)
        print('row',n,'7*C',margin)
        margins.append(margin)
    else:
        assert mode=='pentagon'
        pentagon(B,Q)
assert counts==dict(split=707,parallel=8,pentagon=1)
print('maximum 7*C',max(margins))
print(counts,'PASS')
