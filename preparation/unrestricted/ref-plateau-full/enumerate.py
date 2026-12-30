"""Independent mask enumeration for Sections 3 and 4 of plateau.tex.
Bit 0=r, 1=t, 2=j, 3=k. No import of the author's programs.
Test the low and high ordinary cases separately, the change at t,
and a deliberately weakened high case.
"""
import os, sys
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb
assert __debug__
V=(1,2,4,8)
UR=15
R,T,J,K=V
edges=tuple(x for x in range(16)if x.bit_count()==2)
subsets={v:tuple(x for x in range(16)if x&v==x)for v in range(16)}
users=tuple(x for x in range(16)if x.bit_count()<=2)
active_vertices={mask:tuple(x for x in V if x&mask)for mask in range(16)}
def dims(n,t=4):
    if t:
        for i in range(n+1):
            for rest in dims(n-i,t-1):
                yield (i,*rest)
    else:
        yield ()
def accept(graph,d,wide,pairs,free,tests,blocked,must,mode):
    known=must.copy()
    positive=0
    for s in V:
        remaining=UR^s
        for i in active_vertices[remaining]:
            if blocked[s]&i:
                remaining^=i
        for a in active_vertices[free]:
            if a==s:continue
            for i,k in pairs[a]:
                if s==i and must[k]&i:remaining &= UR^k
                if s==k and must[i]&k:remaining &= UR^i
        if must[s]&~remaining:return False
        n=len(tests[s])
        if mode in ('high','weaker'):
            full=n==3 and (mode=='high' or s==R or remaining&R)
            minimum=3 if full else 2
        else:
            minimum=2 if n or (s==T and mode=='positive') else 1
        if remaining.bit_count()<minimum:return False
        # Both arrows when only two remain with a test. No use of
        # stronger positive-line checks outside the low case.
        if remaining.bit_count()==2 and (n or (s==T and mode=='positive')):
            known[s]|=remaining
            if n==3 and mode=='low':
                positive |= sum(i for i in active_vertices[remaining&graph[s]] if d[i]==1)
    for s in V:
        if free&s and any(known[i]&k and known[k]&i for i,k in pairs[s]):
            return False
    if mode=='low':
        for s in V:
            for i,k in pairs[s]:
                if i&positive and k&positive:
                    if (known[i]&k and known[k]&i and (i|k) in tests[s] and
                        not any((setmask&s) and not (setmask&(i|k))for setmask in wide)):
                        return False
                    if s&positive:
                        i_users=[v for v in wide if v&i]
                        k_users=[v for v in wide if v&k]
                        if len(i_users)==1 and i_users==k_users:return False
    return True
def run(compressed):
    counts=[0]*5
    modes=('united','positive','zero') if compressed else ('low','high','weaker')
    final={mode:set() for mode in modes}
    for graph_mask in range(64):
        off=tuple(e for p,e in enumerate(edges)if graph_mask>>p&1)
        graph={v:sum(e^v for e in off if e&v)for v in V}
        axes=tuple(e for e in edges if e not in off)
        triangles={s:tuple(active_vertices[e] for e in off if e&graph[s]==e) for s in V}
        for dims0 in dims(len(off)):
            charge=len(axes)+sum(dims0)
            if charge-max(dims0)<2:continue
            d=dict(zip(V,dims0))
            missing=[i for i in (T,J,K)if not d[i]and graph[i]]
            if compressed and missing:continue
            for z in range(7-charge):counts[z]+=comb(10+z,z)
            if any(graph[i].bit_count()!=1 for i in missing):continue
            if len({(i|graph[i])for i in missing})>1:continue
            pairs={s:tuple((i,k)for i,k in triangles[s]if d[i]==d[k]==1)for s in V}
            choices=[tuple(x for x in subsets[UR^i]if x.bit_count()<=d[i])for i in V]
            # Pre-discard all choices of users that would force an arrow
            # at a rank-zero target not even reachable before marking.
            available=[]
            for z in range(7-charge):
                for wide in combinations_with_replacement(users,z):
                    free=UR
                    for a in wide:free &= UR^a
                    must={s:UR^s for s in V}
                    for w in wide:
                        for s in active_vertices[w]:must[s]&=w
                    if any(not d[i]and (i&graph[s] or i==R and not compressed)
                           for s in V for i in active_vertices[must[s]]):continue
                    if any(must[i]&k and must[k]&i for s in active_vertices[free]for i,k in pairs[s]):continue
                    unique={s:next(w for w in wide if w&s) for s in V if sum(bool(w&s)for w in wide)==1}
                    available.append((wide,free,must,unique))
            if not available:continue
            for marks0 in product(*choices):
                marks=dict(zip(V,marks0))
                unavailable={s:sum(i for i in V if i!=s and (marks[i]&~s).bit_count()==d[i])for s in V}
                blocked={s:unavailable[s]&(graph[s] | (0 if compressed else R)) for s in V}
                tests={}
                for s in V:
                    allowed=UR^s
                    for i in V:
                        if marks[i]&s:allowed &= UR^i
                    if compressed and s==T and graph[R]&(J|K)!=J|K:
                        allowed &= UR^R
                    tests[s]=[e for e in off if e&allowed==e]
                for wide,free,must,unique in available:
                    if any(blocked[s]&must[s]for s in V):continue
                    if compressed and any(unavailable[s]&i and k!=R and d[k]==1 and unique[s]&k
                                          for s in unique for i in active_vertices[graph[s]]
                                          for k in active_vertices[graph[s]&graph[i]]):continue
                    for mode in modes:
                        if accept(graph,d,wide,pairs,free,tests,blocked,must,mode):
                            final[mode].add((axes,dims0,wide,marks0))
    print('compressed',compressed,'initial',counts,flush=True)
    for kind,answer in final.items():
        print(kind, len(answer), sorted(Counter(len(x[2])for x in answer).items()),flush=True)
        if kind!='weaker':
            assert all(not any(x[3])for x in answer)
    return counts,final
if __name__=='__main__':
    print(sys.version,sys.platform,__import__('platform').machine(),(os.nice(0) if hasattr(os,'nice') else 'n/a'), flush=True)
    expected=set()
    for x in [T,J,K]:
        matching=tuple(sorted((R|x,UR^(R|x))))
        expected.add((matching,(1,1,1,1),(),(0,)*4))
        expected.add(((),(1,)*4,matching,(0,)*4))
    changed=expected|{(edges,(0,)*4,(),(0,)*4)}
    for x in [T,J,K]:
        changed.add((tuple(sorted((R|x,UR^(R|x)))),(0,1,1,1),(UR^(R|x),),(0,)*4))
    counts,old=run(False)
    assert counts==[2767,14157,32670,38610,15015]
    assert old['low']==old['high']==expected and expected < old['weaker']
    print('new when unavailable root is not checked at n=3', len(old['weaker']-expected),
          'first extra',min(old['weaker']-expected),flush=True)
    assert len(old['weaker']-expected)==27
    counts,new=run(True)
    assert counts==[245,693,726,286,0]
    assert all(v==changed for v in new.values())
    print('survivors as axis masks, dimensions, user masks, mark masks')
    for s in sorted(changed): print('ordinary+combined' if s in expected else 'combined only', s)
    print('PASS')
