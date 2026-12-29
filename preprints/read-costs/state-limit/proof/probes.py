"""Enumerate the exact skip and final read probabilities from position subsets."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from platform import python_version, system, machine

def vectors(n,k):
    for w in combinations(range(n+k-1),k-1):
        a=(-1,*w,n+k-1)
        yield tuple(b-c-1 for b,c in zip(a[1:],a))

def add(z,i):
    a=list(z)
    a[i]+=1
    return tuple(a)

def rank(rows):
    basis={}
    for row in rows:
        a=list(map(Q,row))
        for c in sorted(basis):
            a=[v-a[c]*w for v,w in zip(a,basis[c])]
        for j,q in enumerate(a):
            if q:
                basis[j]=[v/q for v in a]
                break
    return len(basis)

def check(K):
    V=tuple(range(K))
    u=(1,)*K
    D2=comb(K+2,2)
    @lru_cache(None)
    def counts(z):
        pos=[letter for letter,num in enumerate(z) for _ in range(num)]
        out=Counter()
        for subset in combinations(range(len(pos)),K):
            letter_counts=Counter(pos[q] for q in subset)
            out[tuple(letter_counts[a] for a in V)]+=1
        return out
    @lru_cache(None)
    def skip(z):
        rows=[counts(add(z,a)) for a in V]
        result=rows[0].copy()
        for row in rows[1:]:
            result &= row
        return result
    def Z(z,i,t):
        w=add(z,i)
        return counts(add(w,t))[u]-skip(w)[u]
    def missing(z):
        return frozenset(a for a in V if z[a]==0)
    def h(i,j):
        return tuple(1+(d==j)-(d==i) for d in V)
    def H(z,i,t):
        if t==i:
            return Z(z,i,i)
        return Z(z,i,t)-Q(1,3)*sum(val*prod(y[q] for q in V if q not in (i,t))
                for y,val in skip(z).items() if missing(y)=={i,t})
    hist=list(vectors(K,K))
    pasts=list(vectors(K+1,K))
    assert len(hist)==comb(2*K-1,K)
    blocks=0
    pair_blocks=0
    for J in set(map(missing,hist)):
        ys=[y for y in hist if missing(y)==J]
        rows=[add(y,next(a for a in V if a not in J)) for y in ys]
        assert rank([[skip(z)[y] for y in ys] for z in rows])==len(ys)
        blocks+=1
        if len(J)==2:
            pair_blocks+=1
            i,t=sorted(J)
            doubles=[y for y in ys if max(y)==2]
            triples=[y for y in ys if max(y)==3]
            assert len(doubles)==comb(K-2,2) and len(triples)==K-2
            assert rank([[skip(z)[y] for y in doubles] for z in rows])==len(doubles)
            for y in triples:
                j=y.index(3)
                for z in (add(y,j),add(y,i),add(y,t)):
                    assert {v for v in ys if skip(z)[v]}=={y}
            for z in pasts:
                if missing(z)==J:
                    assert H(z,i,t)==H(z,t,i)==0
                    assert Z(z,i,t)==prod(q for q in z if q)
    for i in V:
        zz=[]
        for j in V:
            G=add(u,j)
            assert Z(G,i,i)==0
            if j==i:
                continue
            q=h(i,j)
            C=add(q,j)
            assert skip(q)=={q:1}
            assert all(Z(add(q,t),i,t)==0 for t in V)
            assert (H(C,i,i),*[H(C,i,t) for t in V if t!=i])==(2,*[int(j!=t) for t in V if t!=i])
            zz.append([H(C,i,t) for t in V])
            read=counts(add(G,i))-skip(G)
            assert read[u]==1
            assert all(read[h(g,j)]==1 for g in V if g!=i and g!=j)
            assert K-2 < Q(D2,K+1)
            assert counts(add(add(C,i),i))[q]==3
            for g in V:
                if g in (i,j):
                    continue
                P=add(q,g)
                assert Z(P,i,i)==2
                assert all(H(P,i,t)==(0 if t in (j,g) else Q(2,3)) for t in V if t!=i)
                assert counts(add(add(P,i),i))[q]==2
                assert counts(add(add(P,g),i))[h(g,j)]==1
                zz.append([H(P,i,t) for t in V])
        assert rank(zz)==K
    print(f"K={K} histograms={len(hist)} pasts={len(pasts)} union_blocks={blocks} "
          f"pair_blocks={pair_blocks} H_rank={K} first_skip_in_D2_units={Q(D2,K+1)} OK")

if __name__=="__main__":
    assert __debug__
    print(system(),machine(),python_version())
    for K in (3,4,5):
        check(K)
