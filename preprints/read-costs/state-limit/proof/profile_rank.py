"""Exact finite proof about the cover and its row profiles.
Use integers even in elimination. No numerical ranks or tolerances.
"""
import math
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_


@lru_cache(maxsize=131072)
def linear_equations(n, vectors):
    """Integer equations vanishing on the row span, and its dimension."""
    W = list(vectors)
    pivots = []
    for c in range(n):
        i = len(pivots)
        p = next((p for p in range(i, len(W)) if W[p][c]), None)
        if p is None:
            continue
        W[i], W[p] = W[p], W[i]
        pivots.append(c)
        u = W[i]
        for j, v in enumerate(W):
            if i != j and v[c]:
                w = tuple(x*u[c] - y*v[c] for x, y in zip(v, u))
                g = math.gcd(*w) or 1
                W[j] = tuple(x//g for x in w)
    out = []
    scale = math.prod(W[i][c] for i, c in enumerate(pivots))
    for j in range(n):
        if j in pivots:
            continue
        x = [0]*n
        x[j] = scale
        for i, c in enumerate(pivots):
            x[c] = -scale*W[i][j]//W[i][c]
        out.append(tuple(x))
    return len(pivots), tuple(out)


def subsets(n):
    return [x for x in range(1, 1 << n) if x.bit_count() <= 2]


def options(n):
    # A vertex set is the bit mask of its members.
    for D in [0] + subsets(n):
        for T in range(1, 1 << n):
            if D & ~T == 0 and (D.bit_count() < 2 or T == D):
                yield D, T


def permitted(B, state):
    D, T = state
    return (D & ~B) == 0 and (B & ~T) == 0


def profile(B, n):
    return (6,) + tuple(0 if B & (1 << t) else 4 - B.bit_count()
                        for t in range(n))


def compatible(n, rectangles, anchors):
    m = n+1
    d = len(rectangles)
    rows = subsets(n)
    M = [profile(B, n) for B in rows]
    eligible = [tuple(j for j, R in enumerate(rectangles) if permitted(B, R))
                for B in rows]
    def open_at(B, t):
        return not B & (1 << t) and any(t == y and B & (1 << x)
                                         for x, y in anchors)
    # A state vector v has nonnegative v[0]. A known value a means
    # 6*v[t+1] = a*v[0], also when both entries are zero.
    known = {(j, t): 0 for j, (_, T) in enumerate(rectangles)
             for t in range(n) if T & (1 << t)}
    def record(j, t, a):
        if known.setdefault((j, t), a) != a:
            # At a sole eligible state the diagonal must be positive.
            return False
        return True
    for B, row, E in zip(rows, M, eligible):
        assert E
        if len(E) == 1:
            for t in range(n):
                if not open_at(B, t) and not record(E[0], t, row[t+1]):
                    return 'sole'
    def violates():
        for B, row, E in zip(rows, M, eligible):
            for t in range(n):
                if not open_at(B, t) and all((j, t) in known for j in E):
                    nums = [known[j, t] for j in E]
                    if not min(nums) <= row[t+1] <= max(nums):
                        return True
        return False
    if violates():
        return 'interval'

    # One extra basis vector for each anchored correction, even if it is
    # used with different signed coefficients on different rows.
    allowed = []
    for B, E in zip(rows, eligible):
        bits = sum(1 << j for j in E)
        for a, (x, t) in enumerate(anchors):
            if B & (1 << x) and not B & (1 << t):
                bits |= 1 << (d + a)
        allowed.append(bits)
    def unit(j):
        return tuple(int(k == j) for k in range(m))
    constraints = [set(unit(t+1) for t in range(n) if T & (1 << t))
                   for _, T in rectangles]
    for (j, t), a in known.items():
        constraints[j].add(tuple(-a if k == 0 else 6*x
                                 for k, x in enumerate(unit(t+1))))
    for A in range(1, 1 << (d+len(anchors))):
        size = A.bit_count()
        if size >= m:
            continue
        required = tuple(row for row, mask in zip(M, allowed) if not mask & ~A)
        if len(required) < size:
            continue
        rank, eq = linear_equations(m, required)
        if rank > size:
            return 'rank'
        if rank == size:
            for j in range(d):
                if A & (1 << j):
                    constraints[j].update(eq)

    # The nullspace of the accumulated equations contains the vector
    # of each state. Infer additional exact ratios when it is a line.
    for j, eq in enumerate(constraints):
        _, basis = linear_equations(m, tuple(sorted(eq)))
        if len(basis) == 1 and basis[0][0]:
            v, = basis
            for t in range(n):
                # Only integer ratios are needed for this certificate.
                a, b = 6*v[t+1], v[0]
                if a % b == 0 and not record(j, t, a//b):
                    return 'line'
    if violates():
        return 'tight interval'
    return 'survives'


def enumeration(n, budget):
    rows = subsets(n)
    pairs = [(x, t) for x in range(n) for t in range(n) if x != t]
    cells = [(B, t) for B in rows for t in range(n) if not B & (1 << t)]
    states = list(options(n))
    count = n + len(rows)
    mandatory = (1 << count)-1
    def board(R):
        D, T = R
        piece = D + sum(1 << (n+j) for j, B in enumerate(rows)
                        if permitted(B, R))
        gaps = sum(1 << j for j, (B, t) in enumerate(cells)
                   if permitted(B, R) and not T & (1 << t))
        return piece + (gaps << count)
    pieces = list(map(board, states))
    assert len(set(pieces)) == len(states)
    inverse = dict(zip(pieces, states))
    mask = (1 << len(cells)) - 1
    anchor_bit = [sum(1 << j for j, (B, t) in enumerate(cells)
                      if t == y and B & (1 << x)) for x, y in pairs]
    single = sum(1 << j for j, (B, _) in enumerate(cells) if B.bit_count()==1)
    constraints = Counter()
    print('K', n+1, 'rectangles', len(states), 'anchors', len(pairs),
          'budget', budget, flush=True)
    for d in range(1, budget//2+1):
        extra = min(len(pairs), budget-2*d)
        ways = [(sum(1 << j for j in c),
                 reduce(or_, (anchor_bit[j] for j in c), 0))
                for c in combinations(range(len(pairs)), extra)]
        appeared = 0
        filtered = 0
        checked = 0
        for parts in combinations(pieces, d):
            appeared += 1
            cover = reduce(or_, parts)
            if cover & mandatory != mandatory:
                continue
            uncovered = mask & ~(cover >> count)
            if (uncovered & single).bit_count() > extra:
                continue
            filtered += 1
            for ids, fixed in ways:
                if uncovered & ~fixed:
                    continue
                chosen = tuple(inverse[q] for q in parts)
                anchors = tuple(p for j,p in enumerate(pairs) if ids & (1 << j))
                result = compatible(n, chosen, anchors)
                constraints[result] += 1
                checked += 1
        assert appeared == math.comb(len(states), d)
        print('d', d, 'sets', appeared, 'after basic filter', filtered,
              'with anchors', checked, flush=True)
    print('tests', dict(constraints), flush=True)
    return constraints


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    observed = enumeration(4, 13)
    expected = Counter({'sole': 2028, 'interval': 5764, 'rank': 120,
                        'tight interval': 216})
    assert observed == expected and not observed['survives']
    print('PASS 8128 configurations excluded, K=5, width at least 161')
