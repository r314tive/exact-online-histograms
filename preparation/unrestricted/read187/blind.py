"""Enumerate the eleven cases in common.tex, independent composition-based implementation."""
import itertools as it
from collections import Counter
import hashlib
from pathlib import Path
src=Path(__file__).resolve().parents[2]/'unrestricted/common/common.tex'
V=frozenset(range(4)); focal=0; varying={1,2}
edges=tuple(map(frozenset,it.combinations(sorted(V),2)))
def short(e): return ''.join(str(v) for v in sorted(e))
def partitions(total,n):
    if n==1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in partitions(total-i,n-1): yield (i,)+rest
def configurations(z):
    for D in range(2,7-z):
        for dims in partitions(D,10):
            present=[i for i in range(6) if dims[4+i]]
            for subset in it.product([False,True],repeat=len(present)):
                axes={edges[i]:(dims[4+i],bit) for i,bit in zip(present, subset)}
                yield dims[:4],axes,D
def reason(z,cent,axes,D):
    def hasunit(edge): return axes.get(frozenset(edge),(0,False))[1]
    def off(edge): return frozenset(edge) not in axes
    absent={i for i in V if not cent[i]}
    if max(cent)>D-2: return '1 rank'
    if z>=3:
        if varying-absent: return '1 present opposite'
        if any(value!=(1,True) and edge-absent for edge,value in axes.items()): return '1 varying axis'
    elif any(not hasunit(edge) for edge in edges if edge<=absent): return '1 U'
    excluded={i:absent-{i} for i in V}
    for v in varying:
        edge=frozenset({v,focal})
        if off(edge) or axes[edge]==(1,True):
            if focal in absent: return '2 no source'
            if cent[focal]==1:
                excluded[v].add(focal)
                if z<=2 and off(edge) and v in absent: return '2 fixed'
    mandatory=set()
    for i in V:
        usable=V-{i}-excluded[i]
        positive={t for t in V-{i} if hasunit([i,t])} | usable
        nonzero={t for t in V-{i} if any(t in e for e in axes)} | usable
        if not positive or len(nonzero)<2: return '3 positive or rank'
        if len(positive)==1:
            j=next(iter(positive)); remaining=V-{i,j}
            if remaining<=absent and not hasunit(remaining): return '3 opposite'
            if z<=2 and cent[j]==1 and not hasunit({i,j}) and any(off({j,d}) for d in absent & remaining): return '3 unique'
        mandatory.update((i,t) for t in V-{i}-positive)
    if z==1:
        sources={s for s,t in mandatory}; targets={t for s,t in mandatory}
        if len(sources)>2 or sources & targets: return '4 clash'
        triangles=[V-{t} for t in V if all(off(edge) for edge in edges if t not in edge)]
        if any(tri & absent and any(cent[t]==1 for t in tri) for tri in triangles):return '4 absent triangle'
        neighbors={s for s in V-{focal} if off({s,focal})}
        if max(cent)<=1 and neighbors & varying:
            if neighbors & absent or len(neighbors)>2 or len(neighbors)==2 and off(neighbors):return '4 line'
    return 'survive'
def classify(z,C,A,D):
    assert max([dim for dim,unit in A.values()]+[0])<=1 and D+z==6
    ds=sum(bool(c) for c in C)
    if z==3:
        if ds==1:
            assert C[0] and len(A)==2 and set.union(*(set(e) for e in A))==set(V)
            return 1
        assert ds==2 and C[0] and C[3] and set(A)=={frozenset({1,2})}
        return 2
    if z==2:
        if ds==4: return 5
        assert ds==3 and C[0]
        if not A:
            assert C[0]==2
            return 3
        assert C[1]==C[2]==1 and any(frozenset([x,3]) in A for x in varying)
        return 4
    assert z==1
    if ds==4: return 11
    if ds==3:
        assert C[0] and len(A)==2 and set.union(*(set(e) for e in A))==set(V) and any(frozenset({0,t}) in A for t in V if not C[t])
        return 10
    assert ds==2 and C[0]
    k=next(i for i in V-{0} if C[i])
    assert V-{0,k} in A
    if C[0]==2:
        if C[k]==2: return 6
        assert frozenset({0,k}) in A
        return 7
    assert all(frozenset({0,v}) in A for v in varying)
    return 8 if k not in varying else 9
if __name__=='__main__':
    print("common.tex",hashlib.sha256(src.read_bytes()).hexdigest())
    table=Counter()
    for z in range(1,5):
        histogram=Counter()
        for config in configurations(z):
            status=reason(z,*config)
            histogram[status]+=1
            if status=='survive':
                C,A,D=config
                case=classify(z,*config)
                table[case]+=1
                print('case',case,'z',z,'dims',C,'axes',' '.join(short(edge)+('+' if unit else '-') for edge,(d,unit) in A.items()))
        print('z',z,'unfiltered',sum(histogram.values()),dict(histogram))
    print(sorted(table.items()))
