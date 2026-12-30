"""Independent exact check of the pointwise preparation claims. Python >= 3.10.

No project imports. All targets are calculated from labelled positional
samples. Only integer partitions are used for the initial histogram.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
from operator import and_


def shift(h, i, n=1):
    a = list(h)
    a[i] += n
    assert min(a) >= 0
    return tuple(a)


def sample(h, size):
    word = [i for i, t in enumerate(h) for _ in range(t)]
    out = Counter()
    for selected in combinations(word, size):
        out[tuple(selected.count(i) for i in range(len(h)))] += 1
    assert out.total() == comb(len(word), size)
    return out


@lru_cache(maxsize=256)
def oracle(h):
    k = len(h)
    answers = [sample(shift(h, c), k) for c in range(k)]
    skip = reduce(and_, answers)
    old = [Counter({shift(w, c, -1): n for w, n in (answers[c]-skip).items()})
           for c in range(k)]
    return skip, old, reduce(and_, old)


def first(masked, h, x, t):
    """Unnormalized path weights (denominators K+1 and K+2)."""
    out, s, r, p = (Counter() for _ in range(4))
    for (mask, q), m in masked.items():
        balanced = min(q) > 0
        out[mask+(False,), q] += (t+balanced)*m
        s[q] += (t+balanced)*m
        for i, f in enumerate(q):
            if not f or (balanced and x == i):
                continue
            w = shift(q, i, -1)
            out[mask+(True,), shift(w, x)] += m*f
            r[w] += m*f
            if not balanced:
                p[w] += m*f
    s0, r0, p0 = oracle(h)
    for actual, ref in [(s, s0), (r, r0[x]), (p, p0)]:
        assert actual == Counter({w: t*n for w, n in ref.items()})
    return out


def scale(row, amount):
    assert 0 <= amount <= row.total()
    return Counter({w: Q(amount, row.total())*n for w, n in row.items()}) if amount else Counter()


def group(h, v=None):
    base, withheld = Counter(), Counter()
    for tag, size in [('s', len(h)), ('p', len(h)-1)]:
        for w, n in sample(h, size-(v is not None)).items():
            y = w if v is None else shift(w, v)
            choice = withheld if tag == 'p' and max(y) == 1 else base
            choice[tag, y] += n
    return base, withheld


def rows(h, split=None):
    k, u = len(h), (1,)*len(h)
    d = Q((k-1)*max(6-k, 0), 6)
    def flex(total, v=None, side=None):
        f = Counter()
        for c in range(k):
            allowed = [i for i in range(k) if i not in (v, c)]
            for i in allowed:
                weight = Q(total, len(allowed))
                if split is not None and c == v:
                    partner = 3-v-i
                    weight = split[side, v, partner]
                f[c, shift(u, i, -1)] = weight
        return +f
    single = {}
    if h == u:
        both = Counter({('s', u): 4}) + flex(k-1)
        for v in range(k):
            base, _ = group(h, v)
            assert base.pop(('s', u)) == 1
            base = scale(base, Q((k-1)*(k+3), 3)-d)
            for side in range(2):
                single[side, v] = base + flex(d, v, side)
        return both, single
    g0, _ = group(h)
    both = scale(g0, Q(k+3, 3))
    x = Q(k*(k+3), 6)
    for v in range(k):
        base, U = group(h, v)
        single[1, v] = scale(base, x)
        if h.count(0) >= 2:
            kept = Counter({w: min(n, 2) for w, n in U.items()})
            r = scale(base + kept + (g0-both), 2*x)
        elif h[v] > 0:
            r = scale(base + U, 2*x)
        else:
            pool = base + (g0-both) + Counter({('s', u): 2})
            alpha = (Q((k+1)*(k+3), 3)-d)/(pool.total()+k-1)
            r = scale(pool, alpha*pool.total()) + flex(alpha*(k-1)) + flex(d, h.index(2))
        single[0, v] = r
    return both, single


def cost(z, selected, masses):
    k = len(z)
    s, r, p = oracle(z)
    used = Counter()
    for row, mass in zip(selected, masses[:3]):
        assert all(n >= 0 for n in row.values())
        actual = [sum(n for (tag, w), n in row.items() if tag in ('s', 'p', c)) for c in range(k)]
        assert actual == [mass]*k
        used.update(row)
    skip = Counter({w: n for (tag, w), n in used.items() if tag == 's'})
    prep = Counter({w: n for (tag, w), n in used.items() if tag == 'p'})
    assert skip <= s and prep <= p
    rest = []
    for c in range(k):
        taken = prep + Counter({w: n for (tag, w), n in used.items() if tag == c})
        assert taken <= r[c]
        rest.append(r[c]-taken)
        assert (s-skip).total() + rest[-1].total() == masses[-1]
    ready = prep + reduce(and_, rest)
    assert ready <= p
    return p.total()-ready.total()


def instances(h):
    k = len(h)
    for a in range(k):
        state = first({((), h): 1}, h, a, 1)
        t = shift(h, a)
        for b in range(k):
            final = first(state, t, b, 2)
            masks = Counter()
            for (mask, q), weight in final.items():
                masks[mask] += Q(weight*(k+3), 6)
            assert masks.total() == comb(k+3, k)
            masses = [masks[i, j] for i, j in [(0, 0), (1, 0), (0, 1), (1, 1)]]
            if min(t):
                assert masses[0] + masses[1] == Q((k+2)*(k+3), 3)
            yield a, b, shift(t, b), masses


def caps(k):
    u = (1,)*k
    U = [shift(u, i, -1) for i in range(k)]
    for j in range(k):
        opts = [oracle(shift(shift(u, j), b)) for b in range(k)]
        s = reduce(and_, (o[0] for o in opts))
        assert s[u] == 4 and len(s) == k and s.total() == k+3
        assert all(opts[j][2][U[i]] == 2*(i != j) for i in range(k))
        for c in range(k):
            r = reduce(and_, (o[1][c] for o in opts))
            assert r[U[j]] == (j != c) and r[U[c]] == 0
            other = [n for w, n in r.items() if w not in U]
            assert other == [1]*comb(k-1, 2)
            assert s.total()+sum(other) == 4+comb(k, 2)


def standard(k):
    caps(k)
    u = (1,)*k
    D = comb(k+3, k)
    q = Q((k-1)**2*max(6-k, 0), 6*(k-2))
    result = Counter()
    weighted = Q(0)
    prefixes = 0
    for h in combinations_with_replacement(range(k+1), k):
        if sum(h) != k:
            continue
        orbit = factorial(k)//prod(factorial(n) for n in Counter(h).values())
        arrangements = factorial(k)//prod(factorial(n) for n in h)
        both, single = rows(h)
        for a, b, z, masses in instances(h):
            loss = cost(z, [both, single[0, a], single[1, b]], masses)
            expected = q*(shift(h, a) == shift(u, b))*(1+(h == u))
            if k == 3 and h == u and a != b:
                expected += Q(1, 2)
            assert loss == expected, (h, a, b, loss, expected)
            result[Q(loss, D)] += 1
            weighted += Q(loss, D)*orbit*arrangements
            prefixes += orbit*arrangements
    assert prefixes == k**(k+2)
    mean = weighted/prefixes
    assert mean == {3: Q(7, 270), 4: Q(9, 2560), 5: Q(32, 65625), 6: 0}[k]
    print('K', k, 'histogram-shape/a/b cases', result.total(), 'loss:count',
          ' '.join(f'{v}:{n}' for v, n in sorted(result.items())), 'uniform mean', mean, flush=True)


def biased3():
    cases = list(instances((1, 1, 1)))
    cycle = [(0, 1), (2, 1), (2, 0), (1, 0), (1, 2), (0, 2)]
    profile_set = set()
    for grid in product((0, Q(1, 2), 1), repeat=6):
        params = {}
        for side, v in product(range(2), range(3)):
            i, j = sorted({0, 1, 2}-{v})
            params[side, v, i] = grid[3*side+v]
            params[side, v, j] = 1-grid[3*side+v]
        both, single = rows((1, 1, 1), params)
        vals = {}
        for a, b, z, masses in cases:
            loss = cost(z, [both, single[0, a], single[1, b]], masses)
            if a == b:
                assert loss == 4
            else:
                assert loss == max(params[0, a, b], params[1, b, a])
                vals[a, b] = loss
        p = tuple(vals[edge] for edge in cycle)
        assert min(p[i]+p[i-1] for i in range(6)) >= 1
        profile_set.add(p)
    covers = {p for p in product((0, 1), repeat=6) if min(p[i]+p[i-1] for i in range(6)) >= 1}
    minimal = {p for p in covers if not any(q != p and all(i <= j for i, j in zip(q, p)) for q in covers)}
    assert minimal <= profile_set and sorted(map(sum, minimal)) == [3, 3, 4, 4, 4]
    assert min(map(max, profile_set)) == Q(1, 2)
    assert min(map(sum, profile_set)) == 3
    assert all(min(p[i] for p in profile_set) == 0 for i in range(6))
    print('K 3 splits', 3**6, 'distinct six-edge profiles', len(profile_set),
          'min of maximum', Q(1, 40), 'min of sum', Q(3, 20))
    print('cycle', cycle, 'minimal covers', sorted(minimal))
    for p in combinations_with_replacement(range(11), 3):
        if sum(p) != 10:
            continue
        weight = [p[a]*p[b] for a, b in cycle]
        best = min(sum(v*w for v, w in zip(row, weight)) for row in profile_set)
        assert best == min(sum(weight)//2, 2*min(x*(10-x) for x in p))
    print('K 3 iid edge weights checked on all sorted probability vectors in tenths')


if __name__ == '__main__':
    assert __debug__
    for K in range(3, 7):
        standard(K)
    biased3()
