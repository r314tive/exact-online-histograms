from itertools import product
from math import comb, prod
from collections import Counter
def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for r in compositions(n-i,k-1):
                yield (i,*r)
def F(z):
    return min(prod(z[:i]+z[i+1:]) for i in range(len(z)))
def H(z):
    return tuple(prod(comb(a,b) for a,b in zip(z,t)) for t in V)
def aug(z):
    return H(z)+tuple(F(tuple(y+(i==j) for i,y in enumerate(z))) for j in range(K))
def rank(A,p=101):
    V={}
    for row in A:
        a=[x%p for x in row]
        for j in range(len(a)):
            t=a[j]
            if not t: continue
            if j in V:
                a[j:]=[(x-t*y)%p for x,y in zip(a[j:],V[j])]
            else:
                d=pow(t,-1,p)
                V[j]=[(x*d)%p for x in a[j:]]
                break
    return len(V)
def match(v):
    if not v: yield {}; return
    a,*w=v
    for m in match(w):
        yield {a:None,**m}
        yield {a:a,**m}
    if K==5:
        for b in w:
            for m in match([x for x in w if x!=b]):
                yield {a:b,b:a,**m}
for K in (3,4,5):
    V=list(compositions(K,K))
    N=len(V)
    r0=rank([aug(z) for z in compositions(K+1,K)])
    r1=rank([aug(z) for z in compositions(K+1,K) if min(z)==0])
    r2=rank([H(z)+(F(z),) for z in compositions(K+2,K)])
    assert (r0,r1,r2)==(N+K,N+K-1,N+1)
    print("K N old_rank old_missing_rank old_terminal_rank",K,N,r0,r1,r2)
    if K==3: 
        def det(x):
            a,b,c,d,e,f=x
            return 8+a*d*e+b*c*f-2*(a*c+b*e+d*f)
        print("min ternary det corners",min(det(x) for x in product(range(2),repeat=6)))
        continue
    res=Counter()
    for M in match(list(range(K))):
        A=[[2*(i==j)+(M[i]==j and i!=j) for j in range(K)] for i in range(K)]
        B=[[(i==j)*(1+(M[i]==i)) for j in range(K)] for i in range(K)]
        r=rank([[x-y for x,y in zip(a,b)] for a,b in zip(A,B)])
        assert r==K-sum((v!=None and i<=v) for i,v in M.items())
        delta=rank([[1]+a for a in A+B])-1
        assert delta==K-int(r==0)
        res[(r,r0+delta)]+=1
    print("r,width,count",sorted(res.items()))
