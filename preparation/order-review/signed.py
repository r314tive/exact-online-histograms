"""Exact layer ranks for prep totals adjoining Paper B's joint columns."""
from itertools import combinations_with_replacement,product
from math import comb,gcd,prod

def rank(rows):
    pivots={}
    for r in rows:
        a={j:v for j,v in enumerate(r) if v}
        while a:
            j=min(a)
            if j not in pivots:
                pivots[j]=a
                break
            b=pivots[j]
            g=gcd(a[j],b[j])
            x,y=b[j]//g,a[j]//g
            a={i:v for i in a.keys()|b.keys() if (v:=a.get(i,0)*x-b.get(i,0)*y)}
    return len(pivots)

def check(k):
    I=range(k)
    hist=lambda w:tuple(w.count(i) for i in I)
    hs=list(map(hist,combinations_with_replacement(I,k)))
    u=(1,)*k
    n=len(hs)
    basis={}
    start=[]
    for h,a in product(hs,I):
        w=tuple(h[i]+(i==a) for i in I)
        if w not in basis:
            ordinary=tuple(prod(comb(x,y) for x,y in zip(w,r)) for r in hs)
            # F(w+e_b)=min over excluded i of product of the other counts.
            F=tuple(min(prod(w[j]+(j==b) for j in I if j!=i) for i in I) for b in I)
            basis[w]=ordinary+F
        if min(w)>0:
            start.append((w,h==u,w.index(2)))
        else:
            start.append((w,False,None))
    assert rank(set(basis.values()))==n+k
    def augmented(drop,pairs):
        records=set()
        for w,distinct,j in start:
            # Divide d by q. Oracle is in the joint column space.
            val=[0]*k
            if j is not None:
                val[j]=2 if (distinct or j in drop) else 1
                if distinct and j in pairs:
                    val[pairs[j]]=1
            records.add(basis[w]+tuple(val))
        return rank(sorted(records))
    rks=[augmented(list(range(k-R)),{}) for R in range(k+1)]
    assert rks==[n+2*k-1]+[n+2*k]*k
    print('K',k,'joint',n+k,'augmented for R=0..K',rks)
    if k==5:
        tied=[augmented([2,3,4],{0:1,1:0}),augmented([4],{0:1,1:0,2:3,3:2})]
        assert tied==[n+2*k]*2
        print('K 5 tied R=1,2',tied)
for k in (4,5):
    check(k)
print('OK')
