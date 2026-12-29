"""Independent exact check of the reflected-distance stochastic controllers.
Run with Python 3.9+ (standard library, no -O). No input files or network.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache

A, bit, maps = range(5), range(2), range(4)
ID, NEG, ZERO, ONE = 2, 1, 0, 3  # bit j of f stores f(j).
START, SINK = ("search", 0), ("last", ZERO)
MODES = ("shift", "original", "modified")


def evaluate(f, x):
    return (f >> x) & 1


def maps_after(f, d):
    a, b = evaluate(f, d), evaluate(f, 1 - d)
    return 3 * a, a + 2 * b  # compose with constant d or xor d


def all_states(k):
    for i in range(k + 1):
        yield ("search", i)
        for d, f in product(bit, maps):
            yield ("first", i, d, f)
        for d, flag in product(bit, bit):
            yield ("wait", i, d, flag)
        for m, a, b in product(bit, repeat=3):
            yield ("count", i, m, a, b)
    for f in maps:
        yield ("last", f)
    for f, g in product(maps, repeat=2):
        yield ("pair", f, g)
        for m, a, b in product(bit, repeat=3):
            yield ("final", m, a, b, f, g)


def terminal(k, mode, s):
    if s[0] == "search":
        return Q(1, 4 ** (k - s[1])) if mode == "shift" else Q(0)
    if s[0] in ("first", "wait"):
        _, i, d, stored = s
        return Q(4 * d * evaluate(stored, 0), 3)
    if s[0] == "last":
        return Q(4 * evaluate(s[1], 0), 3)
    if s[0] == "pair":
        return Q(int(mode != "modified") + evaluate(s[1], 0) * evaluate(s[2], 0))
    _, _, m, a, b = s if s[0] == "count" else (None, None, *s[1:4])
    x, y = (0, 0) if s[0] == "count" else (evaluate(s[4], 0), evaluate(s[5], 0))
    return Q(1 + (a - x) * (b - y) if m else x * y)


def transition(k, mode, s, ch):
    d, sep = int(ch == 1), ch == 2

    def two(prefix, f=ID, g=ID):
        return [(prefix + pair, Q(1, 4))
                for pair in product(maps_after(f, d), maps_after(g, d))]

    def pure(t):
        return [(t, Q(1))]

    if s[0] == "search":
        i = s[1]
        if mode == "original" and i == k:
            return pure(SINK)
        if sep:
            bias = Q(1, 4 ** (k - i)) if mode == "shift" else Q(0)
            return [(("count", i, 1, 0, 0), bias), (("count", i, 0, 0, 0), 1 - bias)]
        if i < k:
            return [(("first", i, d, NEG), Q(3, 4)), (("search", i+1), Q(1, 4))]
        return two(("pair",))  # use the first extra left digit now
    if s[0] == "first" and sep:
        return pure(("wait", s[1], s[2], evaluate(s[3], 0)))
    if s[0] in ("first", "last"):
        return [(s[:-1] + (f,), Q(1, 2)) for f in maps_after(s[-1], d)]
    if s[0] == "wait":
        _, i, b, flag = s
        if i:
            return pure(("wait", i - 1, b, flag))
        return pure(("last", NEG if flag and d != b else ZERO))
    if s[0] == "pair":
        if not sep:
            return two(("pair",), *s[1:])
        x, y = evaluate(s[1], 0), evaluate(s[2], 0)
        if mode == "modified":
            return pure(("final", 0, 0, 0, 3 * x, 3 * y))
        return pure(("count", k, 1, x, y))
    if s[0] == "count":
        if s[1]:
            return pure(("count", s[1] - 1, *s[2:]))
        return two(("final", *s[2:]))
    assert s[0] == "final"
    return two(s[:-2], s[-2], s[-1])


def quotient(mode, s):
    """Optional further reduction. States identified here are checked for lumpability."""
    if s[0] in ("first", "wait") and s[-1] == 0:
        return SINK
    if s[0] == "pair":
        if mode == "modified" and ZERO in s[1:]:
            return SINK
        return ("pair", *sorted(s[1:]))
    if s[0] == "count":
        return (*s[:3], *sorted(s[3:]))
    if s[0] == "final":
        _, m, a, b, f, g = s
        if m:
            # 1+(a-f)(b-g) = 1+(-1)^(a+b) (f xor a)(g xor b)
            f, g = f ^ (3*a), g ^ (3*b)
        if not f or not g:
            return ("unit",) if m else SINK
        return ("product", 0 if not m else (-1)**(a+b), *sorted((f, g)))
    return s


def compiled(k, mode):
    allocated = set(all_states(k))
    assert len(allocated) == 21*k + 169
    rows, stop = {}, {}
    for s in allocated:
        stop[s] = terminal(k, mode, s)
        assert 0 <= stop[s] <= 2
        for a in A:
            raw = transition(k, mode, s, a)
            assert all(t in allocated and w >= 0 for t, w in raw)
            assert sum(w for _, w in raw) == 1
            r = defaultdict(Q)
            for t, w in raw:
                if w:
                    r[t] += w
            rows[s, a] = dict(r)
        # 3 and 4 always act as 0. Once the first 2 is seen, 2 acts as 0 too.
        assert rows[s, 3] == rows[s, 4] == rows[s, 0]
        if s[0] in ("wait", "last", "count", "final"):
            assert rows[s, 2] == rows[s, 0]
            assert all(t[0] in ("wait", "last", "count", "final")
                       for a in A for t in rows[s, a])
        assert all(t[0] in ("wait", "last", "count", "final") for t in rows[s, 2])
    reachable, todo = set(), [START]
    while todo:
        s = todo.pop()
        if s in reachable:
            continue
        reachable.add(s)
        todo.extend(t for a in A for t in rows[s, a] if t not in reachable)
    classes = {}
    for s in reachable:
        key = quotient(mode, s)
        projected = []
        for a in A:
            target = defaultdict(Q)
            for t, mass in rows[s, a].items():
                target[quotient(mode, t)] += mass
            projected.append(dict(target))
        signature = (stop[s], projected)
        assert classes.setdefault(key, signature) == signature, (s, key)
    cap = {"modified": 10*k+18, "shift": 13*k+38, "original": 21*k+169}[mode]
    assert len(classes) <= cap
    # Propagate integers with denominator 4^(k+depth). Search is the only
    # phase where a row can require a power larger than 4 in the denominator.
    edges = {(s, a): [(t, w.numerator*4, w.denominator) for t, w in row.items()]
             for (s, a), row in rows.items()}
    return edges, stop, len(reachable), len(classes)


@lru_cache(None)
def gray_value(bits):
    # Independent target via inverse reflected Gray digits and final endpoint.
    r = value = 0
    for ch in bits:
        r ^= int(ch == "1")
        value = 2*value + r
    return Q(value + r, 1 << len(bits))


def check(k, mode, compiler=compiled):
    edges, stop, live, reduced = compiler(k, mode)
    count, errors, first = Counter(), Counter(), {}
    scale = 4**k
    stopnum = {}
    for s, w in stop.items():
        w *= 3*scale
        assert w.denominator == 1
        stopnum[s] = w.numerator

    def visit(w, mass, den):
        n = len(w)
        count[n] += 1
        assert sum(mass.values()) == den
        val = Q(sum(m * stopnum[s] for s, m in mass.items()), den*3*scale)
        u, _, v = w.partition("2")
        h = (gray_value(u) - gray_value(v))**2
        if mode == "shift":
            assert val == h + Q(1, scale)
        else:
            x, y = gray_value(u[k:]), gray_value(v[k:])
            if mode == "original":
                error = -(x - y)**2 / scale if len(u) >= k else Q(0)
            else:
                error = (x**2 - (x - y)**2) / scale if len(u) > k else Q(0)
            assert val - h == error
            if val != h:
                errors[n] += 1
                first.setdefault("above" if val > h else "below", (w, str(val), str(h)))
        if n == 2*k+3:
            return
        for a in range(2 if "2" in w else 3):
            target = defaultdict(int)
            for s, m in mass.items():
                for t, p, q in edges[s, a]:
                    weight, rem = divmod(m*p, q)
                    assert rem == 0
                    target[t] += weight
            visit(w + str(a), target, den*4)

    visit("", {START: scale}, scale)
    for n, c in count.items():
        assert c == 2**n + (n*2**(n-1) if n else 0)
    if mode == "modified":
        assert min(errors) == 2*k+3 and len(first) == 2
        assert first["above"] == ("0"*k+"12"+"0"*k+"1", str(Q(1, scale)), "0")
        assert first["below"] == ("0"*(k+1)+"2"+"0"*k+"1", "0", str(Q(1, scale)))
    elif mode == "original":
        assert min(errors) == k+1
    print(k, mode, compiler.__name__, "allocated", len(stop), "live", live, "optional quotient", reduced,
          "words", sum(count.values()), "up to", 2*k+3, "first error depth", min(errors, default="-"),
          "boundary examples (w, result, H)", first if mode == "modified" else "")


def check_tags():
    # The extra tag fold before step 7 is valid because the base state remains.
    def fold(x, y):
        if x is None:
            return "one" if y == 0 else "zero"
        if y is None:
            return "rs" if x == 0 else "zero"
        return ("one" if x == 0 else "rr") if y == 0 else "zero"

    tags = (None, *A)
    for a, b in product(tags, repeat=2):
        first = a if a in (None, 0) else 1
        assert fold(first, b) == fold(a, b)
    q, s, m0 = Q(1, 6), Q(2, 7), Q(23, 42)
    checks = 0
    for lo, hi in [(Q(0), Q(1, 21)), (Q(1, 84), Q(1, 28)),
                   (Q(0), Q(0)), (Q(1, 21), Q(1, 21))]:
        for cl, ch in product((Q(0), Q(1, 21)), repeat=2):
            if lo == hi and (cl or ch):
                continue
            for x, eta in product(sorted({lo, hi, (lo+hi)/2}), (Q(0), Q(1, 16), Q(1, 4), Q(1))):
                if cl*eta > x-lo or ch*eta > hi-x:
                    continue
                for score in [Q(0), Q(1), Q(4, 3), Q(2)]:
                    f, g = hi + ch*(score-eta), lo - cl*(score-eta)
                    rates = dict(one=1, zero=0, rs=1-(f-x)/(s-x), rr=(x-g)/(m0+x))
                    assert all(0 <= r <= 1 for r in rates.values())
                    for a, b in product(A, repeat=2):
                        lhs = (x*rates[fold(None, None)] + (q-x)*rates[fold(None, b)]
                               + (s-x)*rates[fold(a, None)] + (m0+x)*rates[fold(a, b)])
                        rhs = ((1-f if b == 0 else s-f) if a == 0
                               else (q-g if b == 0 else 0))
                        assert lhs == rhs
                        checks += 1
    print("tag pairs", len(tags)**2, "exact rate identities", checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    check_tags()
    for cutoff, variant in product(range(5), MODES):
        check(cutoff, variant)
    print("PASS")
