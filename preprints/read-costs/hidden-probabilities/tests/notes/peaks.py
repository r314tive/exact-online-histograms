"""Small independent checks from position subsets. Run python3 -IBS tests/notes/peaks.py."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod

stats = Counter()

# Base 16 is greater than every sample size considered. One hexadecimal digit per
# letter encodes its histogram count. itertools selects by position even for ties.
def unit(i):
    return 16 ** i

def key(y):
    return sum(k * unit(i) for i, k in enumerate(y))

def positions(c, a, k):
    letters = [unit(i) for i, x in enumerate(c) for _ in range(x)] + [unit(a)]
    return Counter(map(sum, combinations(letters, min(k, len(letters)))))

@lru_cache(None)
def compositions(k, m):
    if m == 1:
        return [(k,)]
    return [(x,) + tail for x in range(k + 1) for tail in compositions(k - x, m - 1)]

def weight(c, y):
    return prod(comb(x, z) for x, z in zip(c, y))

def rank(rows):
    # Fraction-free elimination on the raw multiplicities.
    rows = [r[:] for r in rows]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[r] = rows[r], rows[pivot]
        for i in range(r + 1, len(rows)):
            x, y = rows[r][j], rows[i][j]
            if y:
                rows[i] = [x * b - y * a for a, b in zip(rows[r], rows[i])]
        r += 1
        if r == len(rows):
            break
    return r

@lru_cache(None)
def evaluate(c, k):
    m, n = len(c), sum(c)
    D = comb(n + 1, min(k, n + 1))
    law = [positions(c, i, k) for i in range(m)]
    stats['laws'] += m
    stats['samples'] += m * D
    assert all(sum(p.values()) == D for p in law)
    ys = compositions(min(k, n + 1), m)
    keys = {key(y) for y in ys}
    assert all(not set(p) - keys for p in law)   # outside this layer every entry vanishes
    C = {q: min(p[q] for p in law) for q in keys}
    mass = Q(sum(C.values()), D)
    if n < k and m >= 2:
        assert mass == 0
    if n + 1 >= k:
        for y in ys:
            stats['common_cells'] += 1
            base = weight(c, y)
            bonuses = [0 if not y[i] else weight(c, y[:i] + (y[i]-1,) + y[i+1:]) for i in range(m)]
            assert C[key(y)] == base + min(bonuses)
            if k <= m:
                assert C[key(y)] == base + (prod(sorted(c)[:-1]) if y == (1,)*m else 0)
    if m >= 2 and 0 < k <= m and n+1 >= k:
        zs = compositions(k-1, m)
        M = []
        for a in range(m):
            row = []
            for z in zs:
                q = key(z) + unit(a)
                entry = law[a][q] - C[q]
                correction = prod(sorted(c)[:-1]) if q == key((1,)*m) else 0
                assert entry == weight(c, z) - correction
                stats['read_cells'] += 1
                row.append(entry)
            assert sum(row) == D - sum(C.values())  # the reindexing has full mass
            M.append(row)
        full = k == m and min(c) > 0
        assert rank(M) == (m if full else 1)
        if not full:
            assert all(row == M[0] for row in M)
        stats['rank_m' if full else 'rank_1'] += 1
    return mass

def cap(m, n):
    if n < m:
        return Q(0)
    q, r = divmod(n, m)
    extra = q**(m-1) if not r else (q+1)**(r-1) * q**(m-r)
    return Q(comb(n, m) + extra, comb(n+1, m))

def count_formula(m, d):
    if d <= m:
        return m**d
    j, r = divmod(d-1, m)
    return m * factorial(m)**j * factorial(m) // factorial(m-r)

def propagate(layer, omit=False):
    # Sorted counts collapse letter permutations. The multiplicity of each edge
    # retains the number of labelled words. Only the best histories per class
    # are kept, since all continuations see the same scores for that class.
    nxt = {}
    for c, (value, multiplicity) in layer.items():
        score = value + (0 if omit else evaluate(c, len(c)))
        for x, choices in Counter(c).items():
            b = list(c)
            b[b.index(x)] += 1
            state = tuple(sorted(b))
            old, cnt = nxt.get(state, (-1, 0))
            if score >= old:
                nxt[state] = (score, multiplicity * choices + (cnt if score == old else 0))
    return nxt

def best(layer):
    mx = max(v for v, _ in layer.values())
    return mx, sum(n for v, n in layer.values() if v == mx)

L = {}
for m in range(2, 6):
    layer = {(0,)*m: (Q(0), 1)}
    total = Q(0)
    for n in range(15):
        for c in layer:
            u = evaluate(c, m)
            vmax = cap(m, n)
            assert u <= vmax
            assert (u == vmax) == (n < m or max(c) - min(c) <= 1)
            stats['pointwise_peak_classes'] += 1
            if n <= 8:
                for k in range(m):
                    assert evaluate(c, k) == (Q(0) if n < k else Q(n+1-k, n+1))
        assert best(layer) == (total, count_formula(m, n))
        total += cap(m, n)
        layer = propagate(layer)
        if m == 5:
            L[n+1] = total
    assert best(layer) == (total, count_formula(m, 15))
    print('m', m, 'd=0..15 PASS, at d=15 peak, maximizing words:', *best(layer))
assert L[15] == Q(126089, 24024)
assert count_formula(5, 15) == 8640000

# B is the best remaining slack on the distinguished branch with the local
# score at n=5 deleted. The other branch has full peak (a cycle avoids 00112).
special = {(0,0,1,2,2): (Q(0), 1)}
for d in range(6, 16):
    special = propagate(special, omit=(d == 6))
    B, _ = best(special)
    assert B == (0 if d == 6 else L[d] - Q(8,21))
    for j in range(7):
        eps = Q(j, 36)
        kink = eps * L[d] / (L[d] - B)
        for W in [kink, (eps+kink)/2, (kink+L[d])/2] + [
                eps + (L[d]-eps)*Q(i, 8) for i in range(9)]:
            t = min(W/L[d], (W-eps)/B) if B else W/L[d]
            assert 0 <= t <= 1
            assert max(t*L[d], eps + t*B) == W
            stats['exact_W_cases'] += 1
    print('d', d, 'L', L[d], 'B', B)
assert Q(1,6) + Q(1,4) * Q(2,7) == Q(5,21) > Q(1,6)

# Direct checks of all five terminal answer columns at the special word,
# interpolated by two private states with rational weights.
c = (2,2,1,0,0)
law = [positions(c, a, 5) for a in range(5)]
ys = set.union(*(set(p) for p in law))
centre, left = key(c), key((1,3,1,0,0))
assert {y:min(p[y] for p in law) for y in ys if all(p[y] for p in law)} == {centre:1}
for j in range(7):
    eps = Q(j,36)
    skip = Q(1,6) - eps
    r = 1 - skip
    read = [{y: Q(p[y],6) - skip*(y == centre) for y in ys} for p in law]
    assert read[0][centre] == Q(1,3)+eps and read[1][left] == Q(1,3)
    s = Q(2,3) + eps
    for i in range(9):
        v = eps + Q(i,8)*(s-eps)
        x, y = (s+v)/2, (s-v)/2
        theta = (v+eps)/(2*v) if v else Q(1,2)
        assert 0 <= theta <= 1
        def colored(a, q, z):
            old = read[a][q]
            return {k:z if k == q else p*(r-z)/(r-old) for k,p in read[a].items()}
        plus = [colored(0, centre, x), colored(1, left, y)] + read[2:]
        minus = [colored(0, centre, y), colored(1, left, x)] + read[2:]
        for rows in [plus, minus]:
            assert all(sum(row.values()) == r and min(row.values()) >= 0 for row in rows)
            assert abs(rows[0][centre] - rows[1][left]) == v
            assert (min(rows[0][centre], rows[1][left]) > 0) == (v < s)
        assert all(theta*plus[a][k] + (1-theta)*minus[a][k] == read[a][k]
                   for k in ys for a in range(5))
        stats['private_row_cases'] += 1

# Small counterexamples to dropping assumptions and to checking only the final prefix.
assert evaluate((0,), 1) == 1  # m=1, n=0
assert evaluate((2,2), 3) == Q(4+1+1,10)  # two nonzero corrections when K>m
def score(w):
    return sum(evaluate((w[:i].count('0'), w[:i].count('1')), 2) for i in range(len(w)))
assert score('0100') == Q(4,3) and score('0011') == 1
assert score('01100') == score('01010')
print('counterexamples PASS')
print('counts', dict(stats))
print('PASS')
