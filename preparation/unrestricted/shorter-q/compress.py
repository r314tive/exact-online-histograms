"""Compressed incidence test with a conditional positive-line test at t.
The positions in order are r,t,j,k. See endpoint.tex. This uses the
independent variant in review-third/check.py with the weaker t rule.
"""
import os, platform, sys
from itertools import combinations as choose, combinations_with_replacement as multic, product, permutations
assert __debug__
print(platform.platform(),sys.version.replace('\n',' '),'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
r,t,j,k = range(4)
V=tuple(range(4))
pairs=tuple(choose(V,2))
def key(i,b):return tuple(sorted((i,b)))
def compile_shape(off,h,wide):
    sources = [[w for w in wide if i in w] for i in V]
    free = {i for i in V if not sources[i]}
    lines={i for i in V if h[i]==1}
    neigh=[{b for b in V if key(i,b) in off} for i in V]
    required={(i,b) for i,b in permutations(V,2) if all(b in w for w in sources[i])}
    forbidden={(i,b) for i,b in permutations(lines,2) if b in neigh[i] and
               (b,i) in required and neigh[i].intersection(neigh[b],free)}
    if required & forbidden: return
    triangles=[(i,b,c) for i,b,c in permutations(V,3)
               if b in neigh[i] and c in neigh[b] and c in neigh[i]]
    if h[r]==0 and any(c==r and b in lines and len(sources[i])==1 and b in sources[i][0]
                       for i,b,c in triangles):return
    marks=[tuple(S for count in range(min(3,h[b])+1)
                 for S in choose([i for i in V if i!=b],count)) for b in V]
    for mark in product(*marks):
        arrows=required.copy()
        tests=set()
        positive=set()
        for i in V:
            avail={b for b in V if b!=i and h[b]>sum(x!=i for x in mark[b])}
            possible={b for b in V if b!=i and (i,b) not in forbidden and (b in avail or b not in neigh[i])}
            if any(u==i and b not in possible for u,b in required):break
            valid={b for b in V if b!=i and i not in mark[b] and
                    ((i,b)!=(t,r) or {j,k}<=neigh[r])}
            trans={edge for edge in off if set(edge)<=valid}
            tests.update((i,edge) for edge in trans)
            # Use neither the weak-target nor the positive-line implication at (t,r).
            if i==t and len(trans)<3:valid.discard(r)
            weak={b for b in possible-avail if b in valid and neigh[b]-{i}}
            strong=possible-weak
            if len(strong)<1+int(bool(trans)):break
            if len(strong)==2 and trans:
                arrows.update((i,b) for b in strong)
                positive.update(strong.intersection(lines,neigh[i],valid))
        else:
            for i,b,c in triangles:
                if (b,c) in arrows and (c,b) in arrows:
                    if b in lines and c in lines and i in free:break
                    if {b,c}<=positive and (i,key(b,c)) in tests and all(b in w or c in w for w in sources[i]):break
                if {i,b,c}<=positive and len(sources[i])==1 and sources[i]==sources[b]:break
            else:
                yield mark

def exhaust():
    axis_count=0
    users=[()] + [(i,) for i in V]+list(pairs)
    for z in range(5):
        total=0
        survivors=[]
        for h in product(range(5-z),repeat=4):
            for na in range(max(0,2+max(h)-sum(h)),7-z-sum(h)):
                for axes in choose(pairs,na):
                    off=set(pairs)-set(axes)
                    if any(h[b]==0 for edge in off for b in edge if b!=r):continue
                    for wide in multic(users,z):
                        total+=1
                        for marks in compile_shape(off,h,wide):
                            survivors.append((axes,h,wide,marks))
        print('z',z,'patterns',total,'survivors',len(survivors))
        assert total==(245,693,726,286,0)[z]
        assert len(survivors)==(4,3,3,0,0)[z]
        for axes,h,wide,marks in survivors:
            print(' ',axes,h,wide,marks)
            assert not any(marks)
            if z==0:
                if h==(0,0,0,0):
                    assert len(axes)==6
                    axis_count+=1
                else:
                    assert h==(1,1,1,1) and len(axes)==2 and set(axes[0]).isdisjoint(axes[1])
            if z==1:
                assert h==(0,1,1,1) and len(axes)==2 and set(axes[0]).isdisjoint(axes[1]) and wide[0]==axes[1]
            if z==2:
                assert h==(1,1,1,1) and not axes and len(wide[0]+wide[1])==4 and set(wide[0]).isdisjoint(wide[1])
    assert axis_count==1

exhaust()
print('PASS compressed incidence projection')
