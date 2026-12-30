"""Adapt rank187/shapes.py. All stationary shared R contacts are in J.
Two runs. Three moving positions with M_r<=1, M_T<5/4 and chi.
Two moving positions at equality with virtual C, M=0 and no chi."""
import os, platform, sys
from itertools import combinations as choose, combinations_with_replacement as bags, permutations,product
from collections import Counter
assert __debug__
V=frozenset(range(4)); r=0
E={frozenset(e)for e in choose(V,2)}
def sub(L,a):
    return [frozenset(t)for n in range(min(a,len(L))+1)for t in choose(L,n)]
def check(A,d,W,chi,stats):
    stats['shapes']+=1
    B=E-A; free=V.difference(*W); lines={i for i in V if d[i]==1}
    missing={i for i in V if not d[i]}
    off=[{j for j in V-{i} if {i,j} in B}for i in V]
    direct=[off[j]|({r} if chi else set())for j in V]
    force=[{i for i in V-{j} if all(j not in w or i in w for w in W)}for j in V]
    tr=[t for t in map(frozenset,choose(V,3)) if all(t-{i}in B for i in t)]
    if len(W)==1 and any(t&missing and t&lines for t in tr):return
    banned=[{i for i in lines&off[j] if j in lines and j in force[i] and off[j]&off[i]&free}for j in V]
    if any(force[j]&(banned[j]|(missing&direct[j])) for j in V):return
    for marks in product(*(sub(V-{i},d[i])for i in V)):
        stats['K']+=1
        req=[]; anchors=[]; pos=set(); costs=Counter();total=0
        for j in V:
            absent={i for i in V-{j} if d[i]==len(marks[i]-{j})}
            s=V-{j}-banned[j]-(absent&direct[j])
            if not s or not force[j]<=s:break
            edges=[e for e in B if j not in e and all(j not in marks[i]for i in e)]
            wk={i:min(off[i]-{j})for i in s&absent if j not in marks[i] and off[i]-{j}}
            lead=9+3*len(edges)-9*len(s-set(wk))
            if lead>0:
                total+=lead
                for e in edges:costs.update(permutations(e))
                for i,k in wk.items():costs[i,k]+=3
            anchors.append(force[j] | (s if edges and len(s)==2 else set()))
            if len(s)==2 and len(edges)>=(2 if chi else 1):
                pos.update(i for i in lines&s&off[j] if j not in marks[i])
            req.append(edges)
        if len(req)<4:continue
        if chi:
            left,right=(max([0]+[v for (i,k),v in costs.items() if i in group]) for group in ({r},V-{r}))
            if 4*total>4*left+5*right or (right and 4*total==4*left+5*right):continue
        elif total:continue
        stats['numeric']+=1
        def ruled_out():
            for t in tr:
                if t<=pos and any(w<t and len(w)==2 and sum(bool(x&w)for x in W)==1 for w in W):return True
                for j in t:
                    i,k=t-{j}
                    if {i,k}<=pos and i in anchors[k] and k in anchors[i] and {i,k}in req[j] and all(j not in w or {i,k}&w for w in W):return True
            return False
        if not ruled_out():yield marks
def short(L):return ''.join(map(str,sorted(L)))or '-'
def name(L):return '.'.join(sorted(map(short,L)))or '-'
def classify(A,d,W,K,chi):
    lines={i for i in V if d[i]==1}
    if not W:
        if not chi and A==E:
            assert not any(d) and not any(K)
            return 'all axes'
        assert lines==V and len(A)==2 and set.union(set(),*A)==V and not any(K)
        return 'clean square'
    if len(W)==2:
        assert lines==V and not A and W[0]|W[1]==V and not any(K)
        return 'matching users'
    assert len(W)==1
    w,=W
    if len(A)==2:
        assert set.union(set(),*A)==V and w in A and not any(K)
        a,b=V-w
        assert d[a]+d[b]==1 and (not chi or d[r]) and w<=lines and len(lines)==3
        return 'one wide, square'
    assert A=={V-w} and (not chi or r in w) and len(w)==2
    assert all(d[i]==(2 if i in w else 0) and K[i]==(w-{i} if i in w else set())for i in V)
    return 'one wide, single axis'
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
for chi in (True,False):
    print('chi',chi,flush=True)
    for z in range(5):
        stats=Counter(); survivors=Counter(); sample=[]
        for n in range(7-z):
            for d in product(range(5-z),repeat=4):
                if not 2+max(d)<=n+sum(d)<=6-z:continue
                for A in map(frozenset,choose(E,n)):
                    for W in bags(sub(V,2),z):
                        for marks in check(A,d,W,chi,stats):
                            survivors[classify(A,d,W,marks,chi)]+=1
                            sample.append((name(A),''.join(map(str,d)),name(W),'.'.join(map(short,marks))))
        print('z',z,'counts',dict(stats),'survivors',sum(survivors.values()),dict(survivors),flush=True)
        for t in sorted(sample):print(*t)
        assert stats['shapes']==(2767,14157,32670,38610,15015)[z]
        assert len(sample)==((3,12,3,0,0)if chi else (4,18,3,0,0))[z]
