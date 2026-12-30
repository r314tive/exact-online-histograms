"""Reprove open coverage using homogeneous inequalities and pairwise extreme rays."""
from itertools import combinations
from math import comb,gcd
from fractions import Fraction
import sys
def dot(x,r):
    return x[0]*r[0] + x[1]*r[1]+x[2]*r[2]
def inv(x):
    return -x[0],-x[1],-x[2]
def prim(x):
    g=gcd(*x)
    return tuple(a//g for a in x) if g>1 else x
def vectors(E):
    V=set()
    for (a,b,c),(d,e,f) in combinations(E,2):
        x=(b*f-c*e,c*d-a*f,a*e-b*d)
        if max(x)<=0: x=inv(x)
        if not any(x) or min(x)<0:continue
        if all(dot(x,r)>=0 for r in E):
            V.add(prim(x))
    return sorted(V)
def barycentre(V):
    s=[0,0,0]
    for v in V:
        s=[p*sum(v)+q*sum(s) for p,q in zip(s,v)] if any(s) else list(v)
    # Halfway to each successive ray, so interior in relative topology.
    return prim(s)
def choices(D,sign):
    pure=D<10
    m=D-(1 if pure else 2)
    C=[comb(m,i) for i in range(m+1)]
    if pure:
        allowed=range(m+1)
    else:
        allowed=sorted(set(range(7))|set(range(D-7,D))|set(range(D//3-4,D//3+6)))
    out=[]
    for step in (1,-1):
        for x in allowed:
            for y in allowed:
                z=D-step-x-y
                if ((y-x)%2,(z-x)%2)!=sign:continue
                h=(x,y,z)
                if min(h)<0 or max(h)>m:continue
                if not pure and (min(h)+step<0 or max(h)+step>m):continue
                rows=[]
                for i in range(3):
                    v=list(h); v[i]+=step
                    if min(v)<0 or max(v)>m:
                        assert pure
                        row=(-1,-1,-1)
                    else:
                        # Intensities are C[v_j] / v_{j+1}; clearing by product(v).
                        A=[C[t] if pure else C[t]*t*v[j-1] for j,t in enumerate(v)]
                        assert any(A)
                        A[i]=-A[i]
                        row=inv(prim(A))
                    rows.append(row)
                out.append(rows)
    return out
def special(D,sign,V):
    if D>=10:return False
    if sign==(1,0) and any(all(v[j]>=(2*D+1)*max(v[k] for k in range(3) if k!=j) for v in V) for j in (0,2)):
        return True
    if D!=7 or len(V)>1:return False
    x,y,z=V[0]
    if sign==(0,0):
        return sorted([x,y,z])==[1,1,5]
    return (x,y,z)==(1,9,1)

def select(paths,V,x):
    best=None
    for A in paths:
        s=[dot(x,a) for a in A]
        if 0 in s or sum(t>0 for t in s)==1:continue
        cut=[a if t>0 else inv(a) for a,t in zip(A,s)]
        counts=[sum(dot(a,v)<=0 for a in cut) for v in V]
        if not any(counts):return cut
        score=(-sum(counts),-max(counts),min(abs(t)/(max(x)*max(map(abs,a))) for a,t in zip(A,s)))
        if best is None or score>best[0]:best=(score,cut)
    return None if best is None else best[1]
def cover(D,sign):
    orthant=[(1,0,0),(0,1,0),(0,0,1)]
    todo=[orthant]
    paths=choices(D,sign)
    count=0
    exc=0
    while todo:
        E=todo.pop()
        V=vectors(E)
        if not V or min(map(max,zip(*V)))==0:continue
        count+=1
        assert count<500,(D,sign,E,V)
        if special(D,sign,V):
            exc+=1
            continue
        x=barycentre(V)
        assert min(x)>0
        cut=select(paths,V,x)
        if cut is None:
            # Try another interior witness in case the first was an allowed exception.
            for j in range(len(V)):
                cut=select(paths,V,barycentre(V[j:]+V[:j]))
                if cut:break
        assert cut,(D,sign,V,x)
        # Keep active facets. Omitting redundant inequalities can only enlarge the search.
        E=[r for r in E if r in orthant or any(dot(r,v)==0 for v in V)]
        for a in cut:
            if all(dot(a,v)>0 for v in V):continue
            todo.append(E+[inv(a)])
            E=E+[a]
    return count,exc

def support(D):
    if D<10:
        L=lambda k:{Fraction(comb(D-1,i),comb(D-1,k-i)) for i in range(k+1)}
        assert L(1).isdisjoint(L(3)) and comb(D-1,2)>D+1
        return
    L=lambda k:{Fraction((D-k)*comb(D-2,i),(k-i)*comb(D-2,k-i)) for i in range(k)}
    for k in (3,4):
        assert L(k).isdisjoint(L(k+2))

assert __debug__
if __name__=='__main__':
    lo,hi=map(int,sys.argv[1:])
    for D in range(lo,hi+1):
        if D==8:continue
        support(D)
        print(D,cover(D,(0,0)),cover(D,(1,0)),flush=True)
