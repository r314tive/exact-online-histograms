"""Finite relaxations of the shared edge argument, no input files or optimization."""
from itertools import combinations as choose, permutations, product, combinations_with_replacement as repeats
from collections import Counter
import os, sys, platform
assert __debug__
V=frozenset(range(4)); T=V-{0}
def edge(i,j):return (1<<i)|(1<<j)
edges=frozenset(edge(i,j) for i,j in choose(V,2))
star={i:{edge(i,j) for j in V-{i}} for i in V}
def powers(values):
    values=sorted(values)
    for k in range(len(values)+1):
        for result in choose(values,k):
            yield frozenset(result)

def channels(S,z):
    # Enumerate unordered labels by possible source sets. For each label, allow
    # arbitrary subsets of the permitted rows to have a full external skip.
    slots=[p for p in powers(S) if 1<=len(p)<=2]
    for labels in repeats(slots,z):
        uses={i:tuple(p for p in labels if i in p) for i in S}
        free={i for i in S if not uses[i]}
        possible={(i,j) for p in labels for i in p for j in V-p}
        for miss in powers(possible):
            yield labels,uses,free,miss

def models(S,budget,z):
    for axis in powers(edges):
        room=budget-z-len(axis)
        if room<0:continue
        for dim in product(range(3),repeat=4): # only test zero, one and >=2
            D=sum(dim)+len(axis)
            if D>budget-z:continue
            if any(not dim[j] and edge(i,j) not in axis for i in S for j in T-{i}):continue
            if any(D-dim[i]<2 for i in S):continue
            for y in range(1+bool(dim[0])):
                yield axis,dim,y

def assess(S,axis,dim,y,uses,free,miss):
    line={i for i in V if dim[i]==1}
    def open_edge(i,j):return edge(i,j) not in axis
    # Zero coordinates force an absent incoming arrow, even at the root.
    if any((i,0) not in miss for i in S-{0}) and not y:return 'y'
    for i in S:
        for j in V-{i}:
            if not dim[j] and open_edge(i,j) and (i,j) not in miss:return 'absent'
    # Witnesses for G must collectively meet the pivot, opposite and rank tests.
    for i in S:
        targets=V-{i}
        pos={j for j in targets if (i,j) not in miss}
        if not pos:return 'no pivot'
        support={}
        for j in targets:
            support[j]=star[j]&axis
            pinned=(j==0 and y) or (j!=0 and open_edge(i,j))
            if dim[j] and (j not in line or j in pos or not pinned):
                support[j]=star[j]
            if j not in pos:support[j]=support[j]-{edge(i,j)}
        if sum(bool(support[j]) for j in targets)<2:return 'rank'
        if len(pos)==1:
            opposite=edge(*(targets-pos))
            if all(opposite not in support[j] for j in targets):return 'opposite'
    for t in free:
        for i,j in choose((S-{t})&line,2):
            if all(open_edge(a,b) for a,b in choose((t,i,j),2)) and (i,j) not in miss and (j,i) not in miss:
                return 'triangle'
        if t and y and 0 in line:
            for j in (S&T&line)-{t}:
                if open_edge(t,j) and open_edge(0,j) and (j,0) not in miss:return 'root'
    # Two distinct active sources sharing their only label on the first source.
    for i,j in permutations(S&T,2):
        if j not in line or not open_edge(i,j) or not open_edge(0,j):continue
        if not uses[i] or any(j not in pair for pair in uses[i]):continue
        if not dim[0] and (i,0) in miss:return 'shared (absent)'
        if y and 0 in line and ((j,0) not in miss or (i,0) in miss):return 'shared (line)'
    return None

def analyze(S,budget):
    print('S',sorted(S),'budget',budget)
    for z in range(budget+1):
        shapes=list(models(S,budget,z))
        if not shapes:continue
        cnt=Counter()
        survivors=set()
        example=None
        for labels,uses,free,miss in channels(S,z):
            for axis,dim,y in shapes:
                result=assess(S,axis,dim,y,uses,free,miss)
                cnt[result]+=1
                if not result:
                    survivors.add((tuple(sorted(axis)),dim,y))
                    example=(labels,sorted(miss))
        print(' z',z,'shapes',len(shapes),'total',sum(cnt.values()),'survivors',cnt[None],'surviving shapes',len(survivors))
        if survivors:print(' sample',sorted(survivors)[:16],example)
        if S==V:assert not survivors
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
    analyze(V,6)
    for exc in ((0,), (3,), (0,1), (2,3)):
        analyze(V-set(exc),5-len(exc))
