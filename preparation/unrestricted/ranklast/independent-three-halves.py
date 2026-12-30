"""Checked separately from shorter-q/spread.py, using each labelled triple.
Extension to a strict budget of 3/2. See EXTENSION.ru.md.
Run as python3 -IBS independent-three-halves.py.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
import os, platform, sys
assert __debug__
V=(0,1,2,3)
r=0
edges=list(combinations(V,2))
triangles=list(combinations(V,3))
others={i:tuple(j for j in V if i!=j) for i in V}
# Masks for users, in particular zero counts the H-only possibility.
users=[u for u in range(16) if u.bit_count()<=2]
assert len(users)==11
def covers(z):
    # stars and bars
    for p in combinations(range(z+10),z):
        W=tuple(users[x-k] for k,x in enumerate(p))
        used=tuple(frozenset(l for l,w in enumerate(W) if w>>i&1) for i in V)
        forced=tuple({i for i in others[j] if used[j]<=used[i]} for j in V)
        yield W,used,forced
def ranks(D,e):
    # d0+d1+d2+d3 = D-e. All rank restrictions tested after generation.
    for a,b,c in combinations(range(D-e+3),3):
        h=(a,b-a-1,c-b-1,D-e+2-c)
        if all(D-h[i]>=2 for i in V):
            yield h
opts={(h,i):tuple(m for m in range(16) if not m>>i&1 and m.bit_count()<=h)
        for h in range(5) for i in V}
def reject(a,costs):
    # Equivalent to supremum comparison with a closed first budget
    # and a strict second budget. Units are quarters.
    sup=4*max(costs[:4])+6*max(costs[4:])
    return 4*a>sup or (4*a==sup and max(costs[4:])>0)
def lab(W,A,h,K):
    def ids(w):
        return ''.join(str(v) for v in V if w>>v&1) or '-'
    return (' '.join(('.'.join(''.join(map(str,e)) for e in A) or '-',
                      ''.join(map(str,h)), '.'.join(sorted(map(ids,W))) or '-',
                      '.'.join(map(ids,K)))))
def walk(z):
    N=Counter()
    left=[]
    for mask in range(64):
        A=tuple(e for k,e in enumerate(edges) if mask>>k&1)
        if len(A)+z>6:continue
        off=tuple(e for e in edges if e not in A)
        tr=tuple(t for t in triangles if all(e in off for e in combinations(t,2)))
        blocked=tuple({i for i in others[j] if i==r or (min(i,j),max(i,j)) in off} for j in V)
        for D in range(len(A),7-z):
            for h in ranks(D,len(A)):
                lines={i for i in V if h[i]==1}
                marks=tuple(opts[h[i],i] for i in V)
                nk=prod(map(len,marks))
                for W,used,must in covers(z):
                    N['shape']+=1
                    N['full']+=nk
                    if z==1 and any(0 in map(h.__getitem__,t) and 1 in map(h.__getitem__,t) for t in tr):
                        N['single']+=nk
                        continue
                    ban=[set() for _ in V]
                    for t in tr:
                        for f in t:
                            if used[f]:continue
                            a,b=set(t)-{f}
                            if a in lines and b in lines:
                                if a in must[b]:ban[a].add(b)
                                if b in must[a]:ban[b].add(a)
                    if any(must[j]&ban[j] for j in V):
                        N['reverse']+=nk
                        continue
                    # A blocked mandatory j -> i requires one remaining
                    # dimension at i, consuming one for every mark other than j.
                    eligible=[]
                    for i in V:
                        need={j for j in others[i] if i in must[j] and i in blocked[j]}
                        eligible.append(tuple(m for m in marks[i] if m.bit_count()<h[i] or
                                                all(m>>j&1 for j in need)))
                    N['unavailable']+=nk-prod(map(len,eligible))
                    for K in product(*eligible):
                        N['checked']+=1
                        anchored=[set(s) for s in must]
                        tested=[]
                        positive=set()
                        pending=[]
                        cc=[0]*16
                        all_lead=0
                        single_fail=False
                        for j in V:
                            unavailable={i for i in others[j] if K[i].bit_count()==h[i] and not K[i]>>j&1}
                            S=set(others[j])-ban[j]-(blocked[j]&unavailable)
                            assert must[j]<=S
                            if not S:break
                            T=tuple((a,b) for a,b in off if j not in (a,b) and not (K[a]|K[b])>>j&1)
                            tested.append(T)
                            U={}
                            for i in S&unavailable:
                                for k in others[i]:
                                    if k!=j and (min(i,k),max(i,k)) in off:
                                        U[i]=k
                                        break
                            a=9+3*len(T)-9*(len(S)-len(U))
                            if a>0:
                                row=[0]*16
                                for i,k in T:
                                    assert i<k
                                    if i or h[0]>1 or h[0]==1 and r not in must[k]:
                                        row[4*i+k]+=1
                                    row[4*k+i]+=1
                                for i,k in U.items():
                                    row[4*i+k]+=3
                                cc=[v+w for v,w in zip(cc,row)]
                                all_lead+=a
                                single_fail=single_fail or reject(a,row)
                            if len(S)==2 and len(T):
                                anchored[j].update(S)
                                if len(T)>=2:
                                    for i in lines&S:
                                        if (min(i,j),max(i,j)) in off and not K[i]>>j&1:
                                            if not i or len(T)>=3:
                                                positive.add(i)
                                            else:
                                                pending.append((i,T))
                        else:
                            N['rows']+=1
                            aggregate_fail=reject(all_lead,cc)
                            if not aggregate_fail:N['numeric']+=1
                            if aggregate_fail and single_fail:continue
                            for i,T in pending:
                                if all(h[0]==0 or h[0]==1 and r in anchored[k] for a,k in T if a==0):
                                    positive.add(i)
                            reason=[]
                            for t in tr:
                                for a,b in combinations(t,2):
                                    j=next(x for x in t if x not in (a,b))
                                    if a not in positive or b not in positive:continue
                                    if b in anchored[a] and a in anchored[b] and (a,b) in tested[j] and not used[j]-used[a]-used[b]:
                                        reason.append('supply')
                                    if j in positive and len(used[a])==1 and used[a]==used[b]:
                                        reason.append('shared')
                            if not aggregate_fail:N[tuple(sorted(set(reason)))]+=1
                            if reason:continue
                            if not single_fail:N['row_final']+=1
                            if not aggregate_fail:
                                left.append(lab(W,A,h,K))
                                N['agg_final']+=1
                                if single_fail:N['row_misses']+=1
    assert sum(N[w] for w in ['single','reverse','unavailable','checked'])==N['full']
    assert len(set(left))==len(left)
    assert N['shape']==(2767,14157,32670,38610,15015)[z]
    assert N['full']==(146449,449394,577368,316602,15015)[z]
    assert N['agg_final']==(3,12,3,0,0)[z]
    print(z,dict(N))
    for word in sorted(left):print(word)
    return left
if __name__=='__main__':
    print(platform.platform(), platform.machine(), sys.version, (os.nice(0) if hasattr(os,'nice') else 'n/a'))
    left=[]
    for z in range(5):left.extend(walk(z))
    assert len(left)==18
    print('PASS 18 labelled configurations before the analytic final cases')
