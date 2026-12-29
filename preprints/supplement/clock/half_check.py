"""Finite audit of the support and numerical claims in the two-layer counting argument.
No policy search, symbolic elimination, or external modules.
The proof of the bound is independent of these checks.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import mul
from functools import reduce
from platform import platform, python_version

def vec(k,word):
    v=[0]*k
    for d in word: v[d]+=1
    return tuple(v)

def append(q,*word):
    v=list(q)
    for d in word: v[d]+=1
    return tuple(v)

def drop(q,d):
    v=list(q); assert q[d]>0; v[d]-=1
    return tuple(v)

def choose(z,y):
    return reduce(mul,(comb(n,m) for n,m in zip(z,y)),1)

def law(z,c,y):
    # Numerators. Compute the common part over all incoming labels.
    k=len(z)
    p=[choose(append(z,b),y) for b in range(k)]
    return min(p),p[c]-min(p)

def order(y):
    support=tuple(d for d,n in enumerate(y) if n)
    return len(support),support,sum(y)-y[support[0]],y

def verify(k):
    alphabet=range(k)
    A=(1,)*k
    N=comb(2*k-1,k)
    H={(i,j):append(drop(A,i),j) for i in alphabet for j in alphabet if j!=i}
    all_H=set(H.values()); low=0
    for word in combinations_with_replacement(alphabet,k):
        y=vec(k,word)
        if y.count(0)<2: continue
        low+=1
        d=word[0]
        for s in (1,2):
            # For this row enumerate all nonzero columns by omitting positions.
            z=word+(d,)*s
            for gone in combinations(range(k+s),s):
                col=vec(k,[v for pos,v in enumerate(z) if pos not in gone])
                assert col.count(0)>=2
                assert col==y or order(col)<order(y)
    assert low+len(all_H)+1==N
    pairs=0
    for (i,j),h in H.items():
        w=append(h,i)
        assert law(h,i,h)==(1,0)
        assert law(w,i,A)==(3,1)
        assert law(append(w,i),i,A)==(6,0)
        for s in (1,2):
            z=append(h,*([j]*s))
            assert {y for y in all_H|{A} if choose(z,y)}=={h}
            assert law(z,i,h)==(comb(s+2,2),0)
        assert law(append(h,j,i),i,h)==(3,0)
        possible={h,A}
        for g in alphabet:
            if g in (i,j): continue
            pairs+=1
            base=drop(h,g)
            y=append(base,i)
            possible.add(y)
            assert {v for v in all_H if choose(v,base)}=={h,H[g,j]}
            assert law(w,i,y)==(1,1)
            assert law(append(h,g),i,h)==(2,0)
            assert law(append(h,g,g),i,h)==(3,0)
            assert law(append(h,g,g),i,y)==(0,1)
            for s in (1,2):
                z=append(h,*([g]*s))
                assert {v for v in all_H|{A} if choose(z,v)}=={h,H[i,g]}
        assert possible=={drop(w,t) for t in alphabet}
        for s in (1,2):
            # Check rejection of y=h on read i against *all* completions v.
            for v in combinations_with_replacement(alphabet,s):
                assert law(append(h,*v),i,h)[1]==0
    D2=comb(k+2,k); D3=comb(k+3,k)
    assert Fraction(2,D2)<Fraction(1,k+1)
    r=Fraction(D2,D3); bad=r/2
    assert r==Fraction(3,k+3)
    assert r+(k-3)*r/3+bad==1-Fraction(3,2*(k+3))<1
    print("PASS K",k,"low",low,"H",len(all_H),"oriented pairs",pairs,
          "width lower",N+comb(k,2),flush=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    print(platform(),python_version())
    for k in range(3,10): verify(k)
