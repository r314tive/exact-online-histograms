"""Independent finite incidence check of RESULT.ru.md. No probabilities discretized."""
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
import os,platform,sys
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
I=frozenset(range(4)); r=0; T=I-{r}
def edge(i,j):return frozenset((i,j))
E=frozenset(map(frozenset,combinations(I,2)))
star={i:frozenset(e for e in E if i in e)for i in I}
arrows=set(permutations(I,2))
options=[frozenset(t)for n in (1,2)for t in combinations(I,n)]
def subsets(s):
    s=sorted(s,key=lambda v:tuple(sorted(v)))
    for n in range(len(s)+1):yield from map(frozenset,combinations(s,n))
def shapes(z):
    for axes in subsets(E):
        if len(axes)>6-z:continue
        for C in product(range(7-z-len(axes)),repeat=4):
            if sum(C)+len(axes)>6-z:continue
            if any(not C[j] and star[j]-axes for j in T):continue
            for y in range(1+bool(C[r])):
                yield axes,C,y
def test(A,C,y,ext,miss):
    use={i:frozenset(p for p,s in enumerate(ext)if i in s)for i in I}
    free={i for i in I if not use[i]}
    if not y and any((i,r)not in miss for i in T):return 'y'
    for i in I:
        out=[j for j in I-{i} if (i,j)not in miss]
        if not out:return 'no pivot'
        def support(j):
            avail=star[j]&A
            if not C[j]:return avail
            if C[j]==1 and (i,j)in miss:
                if (j==r and y) or (j!=r and edge(i,j)not in A):return avail
            return star[j]
        if sum(bool(support(j)) for j in I-{i})<2:return 'rank'
        if len(out)==1 and (I-{i,out[0]})not in set().union(*(support(j)for j in I-{i})):
            return 'opposite'
    for t in free:
        for i,j in combinations(I-{t},2):
            if C[i]==C[j]==1 and not {edge(t,i),edge(t,j),edge(i,j)}&A:
                if (i,j)not in miss and (j,i)not in miss:return 'triangle'
        if t!=r and y and C[r]==1:
            for j in T-{t}:
                if C[j]==1 and not {edge(t,j),edge(r,j)}&A and (j,r)not in miss:
                    return 'root comparison'
    # Shared external serves i,j in T, and no other external serves i.
    # L_i' has j part nonzero at ij and hence at rj. On rj the total
    # value is 1-e_ir. The following cases leave zero for j there.
    for i,j in permutations(T,2):
        if C[j]!=1 or edge(i,j)in A or edge(r,j)in A:continue
        if len(use[i])!=1 or not use[i]<=use[j]:continue
        if C[r]==0 and (i,r)in miss:return 'shared, absent r'
        if C[r]==1 and y and ((i,r)in miss or (j,r)not in miss):return 'shared, y line'
    return 'survives'
for z in range(7):
    n=0
    count=Counter()
    for A,C,y in shapes(z):
        n+=1
        for ext in combinations_with_replacement(options,z):
            possible={(i,j)for s in ext for i in s for j in I-s}
            required=set()if y else {(i,r)for i in T}
            if not required<=possible:continue
            for extra in subsets(possible-required):
                miss=required|extra
                result=test(A,C,y,ext,miss)
                count[result]+=1
                assert result!='survives',(z,A,C,y,ext,miss)
    print('z',z,'dimension/incidence choices after R',n,'external profiles',sum(count.values()),dict(count))
print('PASS incidence')
