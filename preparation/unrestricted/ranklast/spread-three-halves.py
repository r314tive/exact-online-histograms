"""Labeled shape scan. No symmetry pruning, no search over real variables.
All pure suppliers from R with a shared contact are in J.
Uses M_r <= 1, sum_{i != r} M_i < 3/2. See EXTENSION.ru.md for the changed proof.
For tested root edges, the chi identity can reduce a loss term to zero.
"""
import os, platform, sys
from itertools import combinations as choose, combinations_with_replacement as bags, permutations,product
from collections import Counter
assert __debug__
V=frozenset(range(4)); r=0
E={frozenset(e)for e in choose(V,2)}
def sub(L,a):
    return [frozenset(t)for n in range(min(a,len(L))+1)for t in choose(L,n)]
def check(A,d,W,original,stats):
    stats['shapes']+=1
    B=E-A; free=V.difference(*W); lines={i for i in V if d[i]==1}
    missing={i for i in V if not d[i]}
    off=[{j for j in V-{i} if {i,j} in B}for i in V]
    force=[{i for i in V-{j} if all(j not in w or i in w for w in W)}for j in V]
    tr=[t for t in map(frozenset,choose(V,3)) if all(t-{i}in B for i in t)]
    if len(W)==1 and any(t&missing and t&lines for t in tr):return
    # j -> i cannot be an anchor when i -> j is forced, both are lines
    # and there is a clean third vertex in the off-axis triangle.
    banned=[{i for i in lines&off[j] if j in lines and j in force[i] and off[j]&off[i]&free}for j in V]
    if any(force[j]&(banned[j]|(missing&(off[j]|{r}))) for j in V):return
    extra=6-len(A)-sum(d)-len(W) if original else 0
    for marks in product(*(sub(V-{i},d[i])for i in V),sub(V,extra)):
        stats['K']+=1
        two=[]; req=[]; anchors=[]; pos=set(); costs=Counter();total=0
        for j in V:
            absent={i for i in V-{j} if d[i]==len(marks[i]-{j})}
            s=V-{j}-banned[j]-(absent&(off[j]|{r}))
            if not s or not force[j]<=s:break
            edges=[] if j in marks[4] else [e for e in B if j not in e and all(j not in marks[i]for i in e)]
            wk={} if j in marks[4] else {i:min(off[i]-{j})for i in s&absent if j not in marks[i] and off[i]-{j}}
            lead=9+3*len(edges)-9*len(s-set(wk))
            if lead>0:
                total+=lead
                for e in edges:
                    for i,k in permutations(e):
                        if i==r and (d[r]==0 or d[r]==1 and r in force[k]):
                            continue
                        costs[i,k]+=1
                for i,k in wk.items():costs[i,k]+=3
            # At two available targets, n>=1 forces both positive.
            # With n>=2 the root line qualifies. With n=3 every eligible line does.
            anchors.append(force[j] | (s if edges and len(s)==2 else set()))
            if len(s)==2 and len(edges)>=2 and j not in marks[4]:
                eligible={i for i in lines&s&off[j] if j not in marks[i]}
                pos.update(eligible if len(edges)==3 else eligible&{r})
                if len(edges)==2:two.append((eligible,edges))
            req.append(edges)
        if len(req)<4:continue
        root,rest=[max([0]+[v for (i,k),v in costs.items() if i in group]) for group in ({r},V-{r})]
        if (total>root if not rest else 2*(total-root)>=3*rest):continue
        stats['numeric']+=1
        # In a two-target row with n=2 both g>1/2 if all tested root
        # losses vanish. Arrows just inferred are already known here.
        for eligible,edges in two:
            if all(d[r]==0 or d[r]==1 and r in anchors[k]
                   for e in edges if r in e for k in e-{r}):
                pos.update(eligible)
        def ruled_out():
            for t in tr:
                if t<=pos and any(w<t and len(w)==2 and sum(bool(x&w)for x in W)==1 for w in W):return True
                for j in t:
                    i,k=t-{j}
                    if {i,k}<=pos and i in anchors[k] and k in anchors[i] and {i,k}in req[j] and all(j not in w or {i,k}&w for w in W):return True
            return False
        if not ruled_out():yield marks
def classify(A,d,W,K):
    assert not K[4]
    lines={i for i in V if d[i]==1}
    if not W:
        assert lines==V and len(A)==2 and set.union(set(),*A)==V and not any(K)
        return 'clean square'
    if len(W)==2:
        assert lines==V and not A and W[0]|W[1]==V and not any(K)
        return 'two wide labels, matching B-users'
    assert len(W)==1
    w,=W
    if len(A)==2:
        assert set.union(set(),*A)==V and w in A and not any(K)
        a,b=V-w
        assert d[a]+d[b]==1 and d[r] and w<=lines and len(lines)==3
        return 'one wide, square, r inside users' if r in w else 'one wide, square, r outside users'
    assert A=={V-w} and r in w and len(w)==2
    assert all(d[i]==(2 if i in w else 0) and K[i]==(w-{i} if i in w else set())for i in V)
    return 'one wide, single axis'
def short(L):return ''.join(map(str,sorted(L)))or '-'
def name(L):return '.'.join(sorted(map(short,L)))or '-'
def run(original):
    print('original extra bucket',original,flush=True)
    totals=Counter()
    for z in range(5):
        stats=Counter(); survivors=Counter(); sample=[]
        for n in range(7-z):
            for d in product(range(5-z),repeat=4):
                if not 2+max(d)<=n+sum(d)<=6-z:continue
                for A in map(frozenset,choose(E,n)):
                    for W in bags(sub(V,2),z):
                        for marks in check(A,d,W,original,stats):
                            survivors[classify(A,d,W,marks)]+=1
                            sample.append((name(A),''.join(map(str,d)),name(W),'.'.join(map(short,marks))))
        print('z',z,'counts',dict(stats),'survivors',sum(survivors.values()),dict(survivors),flush=True)
        for t in sorted(sample):print(*t)
        totals.update(survivors)
        assert stats['shapes']==(2767,14157,32670,38610,15015)[z]
    assert totals==Counter({'clean square':3,'one wide, square, r inside users':6,
        'one wide, square, r outside users':3,'one wide, single axis':3,
        'two wide labels, matching B-users':3})
if __name__=='__main__':
    print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'),flush=True)
    run(False)
