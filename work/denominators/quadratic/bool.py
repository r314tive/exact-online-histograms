"""Enumerate supports of full 4-cube circuits. Exploratory."""
from itertools import permutations,combinations,product
from functools import cache
from collections import Counter
import math
m=16
I=range(4)
ALL=range(16)
def neighbors(u):return [u^(1<<i)for i in I]
def bit(u,i):return (u>>i)&1
def parity(u):return (-1)**u.bit_count()
def transform(p,v):return [v^sum(bit(u,i)<<p[i]for i in I) for u in ALL]
trans=[transform(p,v)for p in permutations(I)for v in ALL]
def orbit(T):
    return {tuple(sorted(w[x]for x in T)) for w in trans}
def build(T):
    A=[(1,*(bit(u,i)for i in I)) for u in T]
    def det(A):
        if not A:return 1
        return sum((-1)**i*r[0]*det([q[1:]for j,q in enumerate(A) if i!=j]) for i,r in enumerate(A) if r[0])
    c=[(-1)**i*det(A[:i]+A[i+1:]) for i in range(6)]
    if not all(c):return
    assert all(not sum(a*b for a,b in zip(c,s)) for s in zip(*A))
    H=[(parity(u)*c[T.index(u)]//math.gcd(*c) if u in T else 0)for u in ALL]
    if H[T[0]]<0:H=[-x for x in H]
    return H
def circuits():
    seen=set()
    for T in combinations(ALL,6):
        if T in seen:continue
        Y=orbit(T);seen.update(Y)
        H=build(T)
        if H:yield T,H,len(Y)
    assert len(seen)==math.comb(16,6)

def derivative(H,v):return [H[u]for u in neighbors(v)]  # H(v)=0, divided by -t
def inspect(T,H):
    for i in I:
        pairs=[]
        for u in ALL:
            v=u^(1<<i)
            if u>v:continue
            if H[u] or H[v]:
                if H[u]==0:u,v=v,u
                pairs.append((u,v))
        if any(H[u]*H[v]<0 for u,v in pairs):continue
        plus=[v for u,v in pairs if H[u]>0 and H[v]==0]
        minus=[v for u,v in pairs if H[u]<0 and H[v]==0]
        print(' axis',i,'plus',plus,'minus',minus,'ratios +', [H[v^(1<<i)]for v in plus],'-',[H[v^(1<<i)]for v in minus])
if __name__=='__main__':
    for t,h,k in circuits():
        print('support',t,[h[i]for i in t],k)
        inspect(t,h)
