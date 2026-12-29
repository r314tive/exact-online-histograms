"""Direct checks of the two-step theorem. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

def vectors(m, K, upper=None):
    if m == 1:
        if upper is None or K<=upper:
            yield (K,)
        return
    for a in range(K+1 if upper is None else min(upper,K)+1):
        for suffix in vectors(m-1,K-a,None if upper is None else a):
            yield (a,)+suffix

def pair_cost(c):
    m=len(c)
    A=range(m)
    U=tuple(combinations_with_replacement(A,2))
    K=sum(c)
    d=min(c)
    a2=(d+1)*(d+2)
    b2=(d+1)*(K-d)
    def omitted_pair_law(u,v):
        total=list(c)
        total[u]+=1
        total[v]+=1
        law={}
        for i,j in U:
            ways=comb(total[i],2) if i==j else total[i]*total[j]
            if ways>0:
                total[i]-=1
                total[j]-=1
                law[tuple(total)]=ways*2
                total[i]+=1
                total[j]+=1
        assert sum(law.values())==(K+1)*(K+2)
        return law
    P={}
    for u,v in U:
        P[u,v]=P[v,u]=omitted_pair_law(u,v)
    R={}
    for u in A:
        G={g:min(P[u,v].get(g,0) for v in A) for g in P[u,u]}
        assert G[c]>=a2
        for v in A:
            R[u,v]={g:w-G.get(g,0) for g,w in P[u,v].items()}
    assert min(P[u,v][c] for u,v in U)==a2
    formula=[]
    direct=[]
    for v in A:
        Y=(c[v]+1)*max(c[v]-2*d,0)
        assert Y==R[v,v][c]
        H=0
        for a in A:
            if a==v or not c[a]:
                continue
            w=min([c[a]+1]+[2*(c[i]+1) for i in A if i not in (v,a)])
            H+=c[a]*min(w,max(0,2*(c[v]+2)-w))
        F={g:min(R[u,v].get(g,0) for u in A) for g in R[v,v]}
        assert sum(F.values())-F[c]==H
        direct.append(sum(F.values()))
        formula.append(Y+H)
    rho=max(0,b2-min(formula))
    assert rho==max(0,b2-min(direct))
    return Q(rho,(K+1)*(K+2))

def check_I():
    cases=grid=0
    table=[
        '0','3/20 0','2/15 1/15 0','5/42 1/14 1/21 0',
        '5/28 3/28 1/28 1/28 0','1/6 7/72 5/72 1/72 1/36 0',
        '7/45 4/45 1/15 2/45 0 1/45 0']
    for K in range(1,11):
        for m in range(2,K+3):
            optimum=Q()
            for c in vectors(m,K,K):
                cases+=1
                grid+=int(m<=K<=8)
                optimum=max(optimum,pair_cost(c))
            if m>K:
                assert optimum==0
                continue
            s=max(0,m-1-(K-m+1)//2)
            assert bool(optimum)==(K==m+1 or K>2*s)
            if K<=8:
                assert optimum==Q(table[K-2].split()[m-2])
    assert grid==257
    print('I. K+2 omitted-pair laws, residual capacities, formula, positivity, table: PASS.',cases,'classes, including',grid,'in cited grid')

if __name__=='__main__':
    check_I()
