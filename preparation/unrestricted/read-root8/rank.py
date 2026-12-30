"""Finite necessary conditions after compression. At X test only if both changing edges are off-axis.
All sets carry their true labels. 0 = r, 1 = t, i.e., X alters only row 1.
"""
import os
import itertools as it
import collections
assert __debug__
V=frozenset(range(4)); E=frozenset(map(frozenset,it.combinations(V,2)))
def subsets(s,k):
    return [frozenset(t) for i in range(k+1) for t in it.combinations(s,i)]
def show(s): return ''.join(map(str,sorted(s))) or '-'
def show2(s): return '.'.join(sorted(show(x) for x in s)) or '-'
def inspect(A,h,W):
    free=V.difference(*W)
    adj=[{v for v in V-{u} if {u,v} not in A} for u in V]
    one={i for i in V if h[i]==1}
    missing={i for i in V if h[i]==0}
    assert not any(adj[i] for i in missing-{0})
    users=[tuple(w for w in W if i in w) for i in V]
    mandatory=[{j for j in V-{i} if all(j in w for w in users[i])}for i in V]
    ban=[{j for j in one&adj[i] if i in one and i in mandatory[j] and free&adj[i]&adj[j]}for i in V]
    if any((mandatory[i]&(ban[i]|(adj[i]&missing)))for i in V):return
    tri=[V-{i}for i in V if all(t not in A for t in map(frozenset,it.combinations(V-{i},2)))]
    for i in V:
        if len(users[i])==1:
            for j in users[i][0]&one&adj[i]-{0}:
                if missing&adj[j]&adj[i]:return
    for marks in it.product(*(subsets(V-{i},h[i]) for i in V)):
        positive=set()
        arrows=[]; targets=[]; tests=[]
        for i in V:
            absent={j for j in V-{i} if len(marks[j]-{i})==h[j]}
            tgt=V-{i}-ban[i]-(adj[i]&absent)
            if not tgt or not mandatory[i]<=tgt:break
            def safe(j):return i not in marks[j] and ((i,j)!=(1,0) or {2,3} <= adj[0])
            tested=[p for p in E-A if i not in p and all(map(safe,p))]
            small={j for j in tgt&absent if safe(j) and adj[j]-{i}}
            if (not tgt-small) or (len(tgt-small)==1 and tested):break
            # rowwise sum of cross budgets < 3/4; 4M < 3
            active=tgt-small if len(tgt-small)==2 and tested else set()
            positive|={j for j in active&one&adj[i] if safe(j)}
            arrows.append(mandatory[i]|active)
            targets.append(tgt)
            tests.append(tested)
        if len(arrows)<4:continue
        def excluded():
            for i,j,k in it.permutations(V,3):
                if {i,j,k} not in tri:continue
                if i in free and {j,k}<=one and j in arrows[k] and k in arrows[j]:
                    return True
                if {i,j,k}<=positive and len(users[i])==len(users[j])==1 and users[i]==users[j]:return True
                if {j,k}<=positive and j in arrows[k] and k in arrows[j] and {j,k} in tests[i] and all(w&{j,k} for w in users[i]):return True
            return False
        if not excluded():yield marks
def run():
    for z in range(5):
        rem=collections.Counter()
        num=0
        for A in subsets(E,6-z):
            for h in it.product(range(5-z),repeat=4):
                if not 2+max(h)<=len(A)+sum(h)<=6-z:continue
                if any(h[i]==0 and any({i,j} not in A for j in V-{i}) for i in V-{0}):continue
                for W in it.combinations_with_replacement(subsets(V,2),z):
                    num+=1
                    for marks in inspect(A,h,W):
                        rem[(show2(A),''.join(map(str,h)),show2(W),'.'.join(map(show,marks)))]+=1
        print('z',z,'candidates',num,'survivors',sum(rem.values()))
        assert len(rem)==(4,3,3,0,0)[z]
        assert num==(245,693,726,286,0)[z]
        for key in sorted(rem):print(*key)
if __name__=='__main__':run()
