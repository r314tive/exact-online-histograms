"""A small public-clock machine for the three sizes below the threshold.

Only the Python standard library is needed. A transition returns stop
and continuation rows with their probabilities on *each* decision.
The final states are pure skips, prepared reads and normalized flexible
response tables. A repeated state has one row for every input.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from flex import compress
from prepare import S, P, change, target, partial, independent
from math import comb
from itertools import combinations_with_replacement, product
from fractions import Fraction as Q
from collections import Counter
from functools import reduce, lru_cache
from operator import and_

R, O, H = "read", "base", "mask"


def mult(q, f):
    assert f >= 0
    return Counter({w: v*f for w, v in q.items() if v and f})


def normalize(q):
    assert q.total() > 0 and min(q.values()) >= 0
    return mult(q, Q(1, q.total()))


def combine(q, kernel):
    result = Counter()
    for x, v in q.items():
        result.update(mult(kernel(x), v))
    return result


def base(q, x, t):
    k = len(q)
    u = (1,)*k
    answer = Counter({(S, q): t+int(q == u)})
    for d, n in enumerate(q):
        if n and not (d == x and q == u):
            answer[R, change(change(q, d, -1), x)] += n
    assert answer.total() == k+t
    return normalize(answer)


def pieces(row, act):
    return Counter({y: x for (f, y), x in row.items() if f == act})


def decoder(q):
    """Compile the last baseline row before the final letter is seen."""
    k = len(q)
    u = (1,)*k
    out = Counter({(S, q): 3+int(q == u)})
    if q == u:
        flex = tuple(tuple((change(u, g, -1), Q(1, k-1))
                           for g in reversed(range(k)) if g != c) for c in range(k))
        out[R, tuple(tuple(sorted(row)) for row in flex)] = k-1
    else:
        for i, n in enumerate(q):
            if n:
                out[P, change(q, i, -1)] = n
    assert out.total() == k+3
    return normalize(out)


def final(label, c):
    act, data = label
    if act == S:
        return Counter({(S, data): 1})
    if act == P:
        return Counter({(R, change(data, c)): 1})
    assert act == R
    return Counter({(R, change(w, c)): p for w, p in data[c]})


def coded(sk, rd):
    """The residual component of a normalized flexible row is one state."""
    assert min(sk.values(), default=0) >= 0
    assert all(min(r.values(), default=0) >= 0 for r in rd)
    assert len({q.total() for q in rd}) == 1
    prep = reduce(and_, rd)
    out = Counter({(S, y): v for y, v in sk.items()})
    out.update({(P, y): v for y, v in prep.items()})
    m = rd[0].total()-prep.total()
    if m:
        table = tuple(tuple(sorted(normalize(r-prep).items())) for r in rd)
        out[R, table] = m
    assert out.total() == sk.total()+rd[0].total()
    return out


def separate(row, k):
    return pieces(row, S), [independent(row, c) for c in range(k)]


def subtract(sk, rd, terms):
    for s, r in terms:
        assert s <= sk
        assert all(y <= x for x, y in zip(rd, r))
        sk, rd = sk-s, [x-y for x, y in zip(rd, r)]
    return sk, rd


def uniform_rows(h):
    """All active starts with at most one missing type."""
    k = len(h)
    rows = {obs: separate(row, k) for obs, row in partial(h).items()}
    for a, b in product(range(k), repeat=2):
        sk, rd, _ = target(change(change(h, a), b))
        rows[a, b] = subtract(sk, rd, (rows[x] for x in
                                      [(None, None), (a, None), (None, b)]))
    return {obs: coded(*q) for obs, q in rows.items()}


def grouped(label, b):
    """Two copies of h_ig for each double g. Masses after a are omitted."""
    _, i, doubles, k = label
    u = (1,)*k
    reservoirs = Counter()
    W = []
    for g in doubles:
        q = change(change(u, i, -1), g)
        reservoirs[q] = 2
        d = next(x for x in range(k) if x not in (i, g))
        W.append(change(q, d, -1))
    row = combine(reservoirs, lambda q: base(q, b, 2))
    stop = normalize(row)
    dest = Counter()
    flex = next(t for t in decoder(u) if t[0] == R)
    for act in (S, R):
        part = pieces(row, act)
        expected = 4*(k+2)*(k+3)*pieces(stop, act).total()
        mass = mult(combine(part, decoder), (k+2)*(k+3))
        if act == S:
            mass[P, change(u, i, -1)] -= 4
            for w in W:
                mass[P, w] += 2
        elif b != i:
            for w in W:
                mass[P, w] -= 2
            mass[P, change(u, i, -1)] += 4
        else:
            for w in W:
                mass[P, w] -= 2
            for g in range(k):
                if g != i:
                    mass[P, change(u, g, -1)] -= 4
            mass[S, u] += 4
            mass[flex] += 4*(k-1)
        assert mass.total() == expected and min(mass.values()) >= 0
        dest.update({(act, x): Q(v, 4*(k+2)*(k+3)) for x, v in mass.items() if v})
    return stop, dest


def kernels(k):
    u = (1,)*k
    D = comb(k+3, k)
    regularrows = {}

    @lru_cache(None)
    def first(h, a):
        stop = base(h, a, 1)
        dest = Counter()
        for (f, q), v in stop.items():
            if h.count(0) <= 1:
                label = (H, h, a if f == R else None)
            elif (h.count(0) == h.count(2) == 2 and f == R and h[a] == 0
                  and q.count(0) == 1):
                label = ("group", q.index(0), tuple(i for i,v in enumerate(h) if v == 2), k)
            else:
                label = (O, q)
            dest[f, label] += v
        return stop, dest

    def raw_second(label, b):
        if label[0] == O:
            stop = base(label[1], b, 2)
            dest = Counter()
            for (f, q), v in stop.items():
                dest.update({(f, x): v*p for x, p in decoder(q).items()})
            return stop, dest
        if label[0] == "group":
            return grouped(label, b)
        _, h, a = label
        before = pieces(base(h, a if a is not None else 0, 1), S if a is None else R)
        assert before.total()
        stop = combine(normalize(before), lambda q: base(q, b, 2))
        dest = Counter()
        for f in (S, R):
            obs = b if f == R else None
            if h not in regularrows:
                regularrows[h] = uniform_rows(h)
            coded_row = regularrows[h][a, obs]
            assert coded_row.total() == before.total()*pieces(stop, f).total()*D
            dest.update({(f, x): v/(D*before.total()) for x, v in coded_row.items()})
        return stop, dest

    @lru_cache(None)
    def second(label, b):
        stop, dest = raw_second(label, b)
        return stop, compress(dest, R, k)

    return first, second, final


def validate(k, verbose=True):
    u = (1,)*k
    D = comb(k+3, k)
    active1, active2 = set(), set()
    first, second, _ = kernels(k)
    checked = 0
    worst = 0
    bound = Q((k-1)**2 * max(6-k, 0), 3*(k-2)*D)

    def legal(kernel, label):
        saved = None
        for c in range(k):
            stop, dest = kernel(label, c)
            assert all(q.total() == 1 and min(q.values()) >= 0 for q in (stop, dest))
            assert all(isinstance(v, (int, Q)) for q in (stop, dest) for v in q.values())
            assert pieces(stop, S).total() == pieces(dest, S).total()
            obs = pieces(stop, S), pieces(dest, S)
            if saved is not None:
                assert obs == saved
            saved = obs

    @lru_cache(None)
    def truth(z, c):
        sk, rd, _ = target(z)
        row = Counter({(S, y): n for y, n in sk.items()})
        row.update({(R, change(y, c)): n for y, n in rd[c].items()})
        return normalize(row)

    def advance(dest):
        return pieces(dest, S)+pieces(dest, R)

    for letters in combinations_with_replacement(range(k), k):
        h = tuple(letters.count(i) for i in range(k))
        legal(first, h)
        for a in range(k):
            ost, dest = first(h, a)
            assert ost == truth(h, a)
            q1 = advance(dest)
            active1.update(q1)
            for b in range(k):
                ost = combine(q1, lambda x: second(x, b)[0])
                assert ost == truth(change(h, a), b)
                q2 = advance(combine(q1, lambda x: second(x, b)[1]))
                active2.update(q2)
                z = change(change(h, a), b)
                committed = pieces(q2, P)
                ideal = mult(target(z)[2], Q(1, D))
                assert committed <= ideal
                loss = ideal.total() - committed.total()
                assert 0 <= loss <= bound
                if h == u and a == b:
                    assert loss == bound
                worst = max(worst, loss)
                for c in range(k):
                    ost = combine(q2, lambda x: final(x, c))
                    assert ost == truth(z, c), (h, a, b, c, ost-truth(z,c),truth(z,c)-ost)
                    checked += 1
    for label in active1:
        legal(second, label)
    for label in active2:
        legal(lambda q, c: (final(q, c), final(q, c)), label)
    n = comb(2*k-1, k)
    b1 = n-1+(k+1)*(1+k*(k-1))+(k*comb(k-1, 2) if k >= 4 else 0)
    b2 = n+comb(2*k-2, k-1)+{3: 12, 4: 12, 5: 10}[k]
    assert len(active1) <= b1 and len(active2) <= b2
    assert checked == n*k**3 and worst == bound
    if verbose:
        print("PASS exact machine K", k, "terminal words", checked,
              "reached", len(active1), len(active2), "bounds", b1, b2, "worst loss", worst,
              "flexible states", sum(t == R for t, _ in active2), flush=True)
    first.cache_clear()
    second.cache_clear()
    truth.cache_clear()
    return len(active1), len(active2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in (3, 4, 5):
        validate(k)

