"""Exact verifier for signed binary-grid lower bounds. Standard library only.

A state after a read records its cell and one counter per active switch.
Counter K combines a crossed cutoff and a mixed history. The search
software, run-length states and its saved potentials are not needed.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import json
import sys


def require(ok, *reason):
    if not ok:
        raise ValueError(reason)


def logs(x):
    """Enclose log x by summing powers of 1-1/x on a binary lattice."""
    require(1 <= x <= 2, 'log range')
    N = 1 << 100
    a = Q(int((1 - 1/x)*N), N)
    y = sum(a**k/k for k in range(1, 91))
    # Tail <= 2^-90/91. Lattice truncation costs at most 2/N.
    return y, y + Q(1, 1 << 90) + Q(2, N)


def verify(d, bound):
    M,K,L,J = (d[k] for k in ('M','K','L','J'))
    unit = d['unit']
    require(all(type(i) is int for i in [M,K,L,unit,*J]), 'dimensions')
    require(K >= 2 and M >= 1 and L > 0 and unit > 0 and
            J == sorted(set(J)) and J[0] == 0 and J[-1] < M, 'windows')
    active = {t: tuple(j for j in J if j <= t < j+L) for t in range(M)}
    require(all(active.values()), 'cover')
    active[-1] = ()
    endpoints = [Q(1)]
    require(len(d['inverse_ratios']) == M, 'grid length')
    for v in d['inverse_ratios']:
        require(type(v) is int and unit <= 2*v < 2*unit, 'grid ratio')
        endpoints.append(endpoints[-1]*Q(unit, v))
    def ratio(u, v):
        return endpoints[u]/endpoints[v]

    # Rebuild the score directly from the stopped branches and intervals.
    fair = -1
    price, reward = Counter(), Counter()
    intervals = defaultdict(list)
    gain = duration = Q(0)
    hi = []; lo = []
    for t in range(M):
        a,b = logs(ratio(t+1, t))
        lo.append(a); hi.append(b)
    for tag, *args, w in d['weights']:
        require(type(w) is int and w > 0 and all(type(i) is int for i in args), 'weight')
        require(tag in ('cost','costH','evt','evtH','occ','occF'), 'tag')
        branch = tag in ('costH','evtH','occ')
        j = args.pop(0) if branch else fair
        t = args.pop()
        require(0 <= t < M and (not branch or j in active[t]), 'window', tag,j,t)
        if tag in ('cost','costH'):
            for q in range(t+1):
                price[j if j <= q else fair,q] += w
            duration += w*sum(hi[:t+1])
            if branch:
                duration += w*logs(2-ratio(j,t+1))[1]
        elif tag in ('evt','evtH'):
            reward[j,t] += w
        else:
            u = args.pop()
            require(max(j,0) <= u <= t, 'interval')
            intervals[j].append((u,t,w))
            y = ratio(u,t+1)
            gain += w*(1-y)*(1+y-ratio(j,t+1) if branch else 1)
        require(not args, 'row length')
    for t in range(M):
        gain += reward[fair,t]*lo[t] - price[fair,t]*hi[t]
        for j in active[t]:
            z = ratio(j,t)-ratio(j,t+1)
            gain += 2*reward[j,t]*(lo[t]-z)-price[j,t]*(2*hi[t]-z)

    @lru_cache(None)
    def score(j,p,t):
        return sum(w for u,v,w in intervals[j] if p < u <= t <= v)-price[j,t]

    tails = {}
    tail_checks = 0
    for j in J:
        end = min(j+L,M)
        for p in reversed(range(j,end)):
            tails[j,p] = max([0] + [score(j,p,t) + reward[j,t] + tails[j,t]
                                    for t in range(p+1,end)])
            for t in range(p,end):
                require(tails[j,p] >= score(j,p,t) + reward[j,t] + tails[j,t],
                        'tail inequality',j,p,t)
                tail_checks += 1

    def moves(p, state, t):
        seen = dict(zip(active[p],state,strict=True))
        before = [seen.get(j,0) for j in active[t]]
        same = tuple(min(k+1,K) for k in before)
        flip = tuple(K if k else 1 for k in before)
        for mark in (0,1):
            value = 2*score(fair,p,t) + (2-mark)*reward[fair,t]
            for j,k in zip(active[t],before):
                if k == 0:
                    value += 2*score(j,j-1,t)
                elif k < K:
                    value += (1 << k)*(score(j,p,t) + mark*reward[j,t]
                                            + (tails[j,t] if k == K-1 else 0))
            yield same,flip,value

    # Active switches are sorted from oldest to newest, so their counters
    # are weakly decreasing. Include all such vectors, even unreachable ones.
    # Within one cell both successors increase lexicographically unless all
    # counters equal K. At that state both successors are the state itself.
    V = {}
    for p in reversed(range(-1,M)):
        for state in combinations_with_replacement(range(K,0,-1),len(active[p])):
            best = 0
            for t in range(max(p,0),M):
                for same,flip,value in moves(p,state,t):
                    if t == p and same == state:
                        require(flip == state and value <= 0, 'self loop',p,state)
                    else:
                        need = value + V[t,same] + V[t,flip]
                        best = max(best, (need+1)//2)
            V[p,state] = best

    checks = 0
    for (p,state),v in V.items():
        require(v >= 0, 'negative potential')
        for t in range(max(p,0),M):
            for same,flip,value in moves(p,state,t):
                require(2*v >= value+V[t,same]+V[t,flip], 'read inequality',p,state,t)
                checks += 1
    gain -= V[-1,()]
    require(duration > 0 and bound > 0 and gain > bound*duration, 'bound',bound)
    print('states',len(V),'marked moves',checks,'tails',tail_checks,'initial',V[-1,()])
    print('gain',float(gain),'duration',float(duration))
    print('PASS ratio >',Q((10**18*gain)//duration,10**18),'target',bound,flush=True)
    return gain,duration


if __name__ == '__main__':
    path = Path(sys.argv[1])
    verify(json.loads(path.read_bytes()), Q(sys.argv[2]))
