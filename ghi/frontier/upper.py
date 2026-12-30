"""Local obstruction to concentrating all excess on one 14-letter prefix.

Work with five letters. Enumerate the actual stopped output laws directly,
including all 126 possible answers. No LP, policy file or Lean installation.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
from math import comb,prod

A=range(5)
PAIRS=tuple(product(A,A))
N=18018

def hist(n):
    for w in combinations_with_replacement(A,n):
        yield tuple(w.count(i) for i in A)

OUT=tuple(hist(5))

def inc(x,a):
    return tuple(n+(i==a) for i,n in enumerate(x))

def f(x):
    return prod(sorted(x)[:-1])

def meet(vs):
    return tuple(map(min,zip(*vs)))

@lru_cache(None)
def law(y):
    d,r=divmod(N,comb(sum(y),5))
    assert r==0
    p=tuple(d*prod(map(comb,y,g)) for g in OUT)
    assert sum(p)==N
    return p

@lru_cache(None)
def common(x):
    y=meet(law(inc(x,k)) for k in A)
    assert sum(y)*comb(sum(x)+1,5)==N*(comb(sum(x),5)+f(x))
    return y

@lru_cache(None)
def residual(x,a):
    z=tuple(v-u for u,v in zip(common(x),law(inc(x,a))))
    assert min(z)>=0
    return z

def prices(x):
    u=[inc(x,i) for i in A]
    y={(i,j):inc(u[i],j) for i,j in PAIRS}
    c=N-sum(common(x))
    d=[N-sum(common(v)) for v in u]
    # At steps 14 and 15, one or both inputs were not seen.
    p=sum(meet(common(v) for v in u))
    e=sum(meet(common(v) for v in y.values()))
    s=[sum(meet(common(y[k,l]) for l in A)) for k in A]
    assert p==9*(792+2*f(x)) and e==6*(792+3*f(x))
    assert all(s[k]==6*(1287+2*f(u[k])) for k in A)
    outcomes={ij:[] for ij in PAIRS}
    for a in A:
        m={ij:residual(xij,a) for ij,xij in y.items()}
        L={(i,j):meet(m[k,j] for k in A if k!=i) for i,j in PAIRS}
        H={k:meet(m[k,l] for l in A) for k in A}
        for i,j in PAIRS:
            base=c+d[i]-2*N+sum(common(y[i,j]))+sum(L[j,i])
            first=e+sum(L[i,j])
            other=[]
            for k in A:
                if k==i:continue
                union=sum(min(r,l+h) for r,l,h in zip(m[k,j],L[i,j],H[k]))
                other.append(d[k]+p-N+s[k]+union)
            outcomes[i,j].append((base+first,base+min(first,*other)))
    return {ij:tuple(map(min,zip(*rows))) for ij,rows in outcomes.items()}

def main():
    assert __debug__ and len(OUT)==126
    items=[x for x in hist(12) if tuple(sorted(x))==x]
    assert len(items)==47
    data=[(z,x,ij) for x in items for ij,z in prices(x).items()]
    assert len(data)==1175 and all(0<=y<=v for (v,y),_,_ in data)
    print('classes',len(items),'ordered final positions per class',len(PAIRS),'answers',len(OUT))
    for k,target in enumerate((2961,2700)):
        v,x,ij=max((b[k],x,ij) for b,x,ij in data)
        assert v==target
        print(('direct','one alternative')[k],v,N,Q(v,N),x,ij)
    print('PASS necessary conditions only, no attainment claim')

if __name__=='__main__':main()
