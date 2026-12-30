"""Stronger high-cost checks, adapted from inspect-three/high.py.
Only count conditions are implemented. The derivation is in plateau.tex.
"""
import platform,os,sys,runpy
from pathlib import Path
from itertools import permutations, combinations, combinations_with_replacement, product
from collections import Counter
assert __debug__
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
wd=Path(__file__).resolve().parent
ref=runpy.run_path(str(wd.parent/'shorter-q'/'refined.py'))
V=(0,1,2,3) # r,t,j,k
r,t,j,k=V
E=tuple(combinations(V,2))
def powerset(S,cap):return [set(c)for n in range(cap+1)for c in combinations(S,n)]
def solve(mode,weaken=False):
    # positive: positive compressed column on Y. Require at least 2 targets at t
    # zero: X unchanged. Keep both exceptional comparisons when permitted
    # combined: union relaxation of those alternatives
    # high: high aggregate excess before fixing t; at 3 tests require 3 targets
    initial=Counter()
    ans=set()
    compressed=(mode!='high')
    for num in range(5):
        all_w=list(combinations_with_replacement(powerset(V,2),num))
        for axes in powerset(E,6-num):
            graph={v:{w for w in V if w!=v and tuple(sorted([v,w])) not in axes} for v in V}
            triangles=[(s,i,l)for s,i,l in permutations(V,3)if {i,l}<=graph[s]and i in graph[l]]
            cap=6-num-len(axes)
            for h in product(range(cap+1),repeat=4):
                if sum(h)>cap or len(axes)+sum(h)<2+max(h):continue
                missing={v for v in V if v!=r and not h[v]and graph[v]}
                if compressed and missing:continue
                initial[num]+=len(all_w)
                if any(len(graph[v])>1 for v in missing):continue
                if any(w not in graph[v]for v,w in combinations(missing,2)):continue
                lines={v for v in V if h[v]==1}
                marksets=[powerset(set(V)-{v},h[v])for v in V]
                for wide in all_w:
                    users=[{w for w in range(num) if v in wide[w]}for v in V]
                    must={(s,i)for s,i in permutations(V,2)if users[s]<=users[i]}
                    ban={(i,l)for s,i,l in triangles if {i,l}<=lines and not users[s]and(l,i)in must}
                    if ban&must:continue
                    if any(not h[i] and (i in graph[s]or not compressed and i==r)for s,i in must):continue
                    for marks in product(*marksets):
                        used={(s,i)for s,i in permutations(V,2)if len(marks[i]-{s})==h[i]}
                        if compressed and any(l in lines-{r} and (s,i)in used and len(users[s])==1 and
                                             users[s]<=users[l]for s,i,l in triangles):continue
                        impossible=ban|{(s,i)for s,i in used if i in graph[s]or not compressed and i==r}
                        if impossible&must:continue
                        arrows=must.copy()
                        for s in V:
                            edges={e for e in E if s not in e and e not in axes and
                                   all(s not in marks[i]for i in e)}
                            if compressed and s==t and not {j,k}<=graph[r]:
                                edges={e for e in edges if r not in e}
                            remaining={i for i in V if i!=s and(s,i)not in impossible}
                            if mode=='high':
                                needed=3 if len(edges)==3 and (not weaken or s==r or r in remaining) else 2
                            else:
                                needed=2 if edges or (mode=='positive'and s==t) else 1
                            if len(remaining)<needed:break
                            # For high mode it suffices to add arrows only after a test,
                            # matching the ordinary program, even if a stronger test applies.
                            if len(remaining)==2 and (edges or mode=='positive'and s==t):
                                arrows.update((s,i)for i in remaining)
                        else:
                            if any(not users[s]and {i,l}<=lines and {(i,l),(l,i)}<=arrows
                                   for s,i,l in triangles):continue
                            ans.add((tuple(sorted(axes)),h,tuple(tuple(sorted(x))for x in wide),
                                     tuple(tuple(sorted(x))for x in marks)))
    print(mode,dict(initial),Counter(len(x[2])for x in ans))
    return ans

for mode in ('high','combined','positive','zero'):
    expect=ref['expected']('ordinary' if mode=='high' else 'combined')
    ans=solve(mode)
    print('difference',mode,len(ans-expect),len(expect-ans))
    assert ans==expect
    assert len(ans)==(6 if mode=='high' else 10)
    if mode=='high':
        relaxed=solve(mode,True)
        assert ans<relaxed and len(relaxed-ans)==27
        print('PASS 27 extras if three tests do not require three targets when r is unavailable')
print('PASS high and combined, including both branches of the contact argument')
