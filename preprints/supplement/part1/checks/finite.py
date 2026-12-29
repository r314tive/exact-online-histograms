"""Exact two-step certificate. All scaled masses use the integer unit 1/(2T)."""
from itertools import product
from fractions import Fraction as F
from collections import Counter
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def parts(k,m,lo=0):
    if m==1:
        if k>=lo:
            yield (k,)
        return
    for a in range(lo,k//m+1):
        for r in parts(k-a,m-1,a):
            yield (a,)+r

def unit(c,i,d=1):
    return tuple(x+d*(i==j) for j,x in enumerate(c))

def constants(c):
    # Return 2A,2B,2H,2Y. H[v,a] and Y[v] bound a blind read.
    m,k,d=len(c),sum(c),min(c)
    A=(d+1)*(d+2)
    B=(d+1)*(k-d)
    H={}
    least=sorted(range(m),key=c.__getitem__)[:3]
    for v,a in product(range(m),repeat=2):
        if a==v:
            continue
        w=min([c[a]+1]+[2*(c[u]+1) for u in least if u not in (v,a)])
        H[v,a]=c[a]*min(w,max(0,2*(c[v]+2)-w))
    Y=[(x+1)*max(0,x-2*d) for x in c]
    return A,B,H,Y

def price(c):
    A,B,H,Y=constants(c)
    return max(0,B-min(z+sum(H[v,a] for a in range(len(c)) if a!=v)
                       for v,z in enumerate(Y)))

def raw_law(C):
    # Independent enumeration by the two positions omitted, scaled by two.
    x=Counter()
    for i,a in enumerate(C):
        if a>=2:
            x[unit(C,i,-2)]+=a*(a-1)
        for j in range(i):
            if a*C[j]:
                x[unit(unit(C,i,-1),j,-1)]+=2*a*C[j]
    return x

def verify(c):
    k,m,d=sum(c),len(c),min(c)
    M=range(m)
    T=(k+1)*(k+2)
    A,B,H,Y=constants(c)
    e=price(c)
    L={(u,v):raw_law(unit(unit(c,u),v)) for u,v in product(M,repeat=2)}
    G={}
    for u in M:
        G[u]=L[u,0].copy()
        for v in M:
            assert sum(L[u,v].values())==T
            G[u]&=L[u,v]
    assert min(l[c] for l in L.values())==A
    assert min((x+1)*(k+2) for x in c)==A+B
    f=B-e
    for v in M:
        # Derive the entire blind capacity without using the closed form.
        R=[L[u,v]-G[u] for u in M]
        C=R[0].copy()
        for r in R:
            C&=r
        D=min(R[u][c] for u in M if u!=v)
        assert D>=(c[v]-d)*(d+1)*2
        assert R[v][c]==Y[v]
        assert C[c]==min(D,Y[v])
        assert sum(C.values())>=f
        for a in M:
            if a==v:
                continue
            h=unit(unit(c,a,-1),v)
            assert all(G[u][h]==0 for u in M if u!=v)
            assert C[h]==H[v,a]
        assert sum(C.values())==C[c]+sum(H[v,a] for a in M if a!=v)
        # Feasible policy by subtraction, for each first and second letter.
        F=Counter()
        for h,z in C.items():
            F[h]=min(z,f-sum(F.values()))
        assert sum(F.values())==f
        for u in M:
            skip=G[u].copy()
            skip[c]-=A
            assert min(skip.values())>=0
            read=R[u]-F
            assert Counter({c:A})+F+skip+read==L[u,v]
            assert sum(skip.values())+sum(read.values())==T-A-f
            # At the first step, the skip atom is contained in every law.
            assert A+f<=(c[u]+1)*(k+2)
    return e

if __name__=="__main__":
    n=0
    for k in range(1,11):
        for m in range(2,min(k+2,7)+1):
            pairs=[(verify(c),c) for c in parts(k,m)]
            n+=len(pairs)
            e,c=max(pairs)
            if m>=k:
                assert not e
            if m==k-1:
                assert e>0
            print(k,m,F(e,(k+1)*(k+2)),c)
    print("PASS complete fixed-prefix checks",n)
    for k in range(2,26):
        positive=[]
        for m in range(2,k+1):
            actual=any(price(c) for c in parts(k,m))
            s=max(0,m-1-(k-m+1)//2)
            assert actual == (k==m+1 or k>2*s)
            if actual:
                positive.append(m)
        print(k, 'positive for m =', *positive)
    print("PASS sign criterion through K=25")

