"""Independent check of the four-vertex lower bound by comparing row pairs.
Enumerate multisets and all permitted subsets of directed corrections.
This proof uses no matrix elimination.
"""
from collections import Counter
from itertools import combinations


V = tuple(1 << i for i in range(4))
rows = V + tuple(x | y for x,y in combinations(V,2))
rectangles = sorted((D,T) for T in range(1,16) for D in (0,*rows)
                    if D & ~T == 0 and (D.bit_count() < 2 or T == D))
assert len(rectangles) == 53
diagonal = [sum(1 << b for b,B in enumerate(rows)
                if (D & ~B) == 0 and (B & ~T) == 0) for D,T in rectangles]
vertex = [D for D,T in rectangles]
suffix_v, suffix_d = [0]*54, [0]*54
for i in reversed(range(53)):
    suffix_v[i] = suffix_v[i+1] | vertex[i]
    suffix_d[i] = suffix_d[i+1] | diagonal[i]
full = (1 << len(rows))-1
rho = [3 if b < 4 else 2 for b in range(10)]
hits = [sum(1 << b for b,B in enumerate(rows) if B & u) for u in range(16)]
choices = [[u for u in range(16) if not u & x] for x in V]
need = [(full ^ hits[x]) for x in V]
counts = Counter()
survivors = []
limit = 13


def compare(st, E, active, L, cost):
    key = len(st), cost
    counts[key, 'cover'] += 1
    # E[b] contains all group states permitted at row b.
    # active[t] removes those known to contribute zero in column t.
    a = [[0 if T & x else None for x in V] for D,T in st]
    fixed = [[not (B & (x | L[t])) for t,x in enumerate(V)] for B in rows]
    for b,S in enumerate(E):
        if len(S) == 1:
            v, = S
            for t in range(4):
                if fixed[b][t]:
                    if a[v][t] not in (None, rho[b]):
                        return
                    a[v][t] = rho[b]
    counts[key, 'pinned'] += 1
    for b,S in enumerate(E):
        for t in range(4):
            if fixed[b][t]:
                values = [a[v][t] for v in S]
                if None not in values and not min(values) <= rho[b] <= max(values):
                    return
    counts[key, 'interval'] += 1
    for j in range(4):
        for p in range(4,10):
            marked = set()
            for t in range(4):
                if fixed[j][t] and fixed[p][t]:
                    u = E[j] & active[t]
                    if len(u) == 1 and u == (E[p] & active[t]):
                        marked.update(u)
            # If every state at p accounts for a forced 2:3 ratio with
            # the same row j, its diagonal is at most 2/3 of the required 6.
            if marked == E[p]:
                return
    counts[key, 'survives'] += 1
    survivors.append((tuple(L),tuple(st)))


def allocations(indices):
    st = [rectangles[h] for h in indices]
    E = [{k for k,h in enumerate(indices) if diagonal[h] & (1 << b)}
         for b in range(10)]
    assert all(E)
    active = [{k for k,(_,T) in enumerate(st) if not T & x} for x in V]
    gaps = [sum(1 << b for b,S in enumerate(E) if not S & active[t]) & need[t]
            for t in range(4)]
    def walk(t, L, cost):
        if t == 4:
            compare(st, E, active, L, cost)
            return
        for u in choices[t]:
            v = cost + u.bit_count()
            if v <= limit and gaps[t] & ~hits[u] == 0:
                walk(t+1, L+[u], v)
    walk(0, [], 2*len(st))


def search(n, start=0, indices=(), covered=0, present=0):
    if n == 0:
        if present == 15 and covered == full:
            allocations(indices)
        return
    for i in range(start,53):
        if present | suffix_v[i] != 15 or covered | suffix_d[i] != full:
            break
        search(n-1, i, (*indices,i), covered | diagonal[i], present | vertex[i])


def exact_cover(n):
    """No correction allowed. Branch on the first uncovered cell.

    For each multiset choose the least available index covering this
    cell. Only smaller candidates for this very cell can be excluded.
    The chosen index remains available because repetitions are allowed.
    """
    from itertools import combinations_with_replacement
    cells = [(b,t) for b in rows for t in V if not b&t]
    masks = []
    for k,(d,u) in enumerate(rectangles):
        off = sum(1<<j for j,(b,t) in enumerate(cells)
                  if not d&~b and not b&~u and not u&t)
        masks.append(vertex[k] | (diagonal[k]<<4) | (off<<14))
    # Try the off-diagonal entries before diagonals and vertices.
    options = [sum(1<<k for k,m in enumerate(masks) if m&(1<<i))
               for i in range(14+len(cells))]
    def walk(left, allowed, chosen):
        if not left:
            ids = [k for k in range(53) if allowed&(1<<k)]
            for fill in combinations_with_replacement(ids,n-len(chosen)):
                allocations(tuple(sorted(chosen+fill)))
            return
        if len(chosen)==n:
            return
        possible = allowed & options[left.bit_length()-1]
        while possible:
            bit = possible & -possible
            k = bit.bit_length()-1
            rest = left & ~masks[k]
            if not rest or len(chosen)+1 < n:
                walk(rest,allowed,chosen+(k,))
            possible ^= bit
            allowed ^= bit
    walk((1<<(14+len(cells)))-1,(1<<53)-1,())


def enumerate_covers(budget=13, pair_incidence=False):
    """Include repeated rectangles. For equality require each vertex on a pair."""
    global limit
    limit = budget
    assert limit in (13,14)
    counts.clear()
    survivors.clear()
    for i, (D,T) in enumerate(rectangles):
        vertex[i] = D if not pair_incidence or T.bit_count() >= 2 else 0
    for i in reversed(range(len(rectangles))):
        suffix_v[i] = suffix_v[i+1] | vertex[i]
    for d in range(1+budget//2):
        if 2*d==budget:
            exact_cover(d)
        else:
            search(d)
    return list(survivors)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    assert enumerate_covers() == []
    for k in sorted({k for k,test in counts}):
        print('d, cost', k, *(counts[k,t] for t in ('cover','pinned','interval','survives')))
    assert sum(counts[k,'cover'] for k in ((5,13),(6,13))) == 8128
    assert {k for k,t in counts} == {(5,12),(5,13),(6,12),(6,13)}
    assert counts[(6,13),'interval'] == 336
    assert counts[(6,12),'interval'] == 15
    assert not any(t == 'survives' for k,t in counts)
    print('PASS direct comparison of one- and two-vertex rows')

