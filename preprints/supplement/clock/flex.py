"""A common set of terminal flexible rows for K=3,4,5.

Each table has one column for each incoming symbol c. An entry
(g, p) selects the old histogram U_g with probability p.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def dictionary(k):
    assert k in (3, 4, 5)
    alphabet = range(k)
    U = [tuple(int(i != g) for i in alphabet) for g in alphabet]
    d = Q((k-1)*(6-k), 6)

    def table(f):
        ans = []
        for c in alphabet:
            row = {U[g]: Q(f(g, c)) for g in alphabet}
            assert min(row.values()) >= 0 and sum(row.values()) == 1
            ans.append(tuple(sorted((w, p) for w, p in row.items() if p)))
        return tuple(ans)

    def G(v):
        return table(lambda g, c: Q(int(g not in (v, c)), k-len({v, c})))

    def H(v):
        return table(lambda g, c: int(g == v) if c != v else Q(int(g != c), k-1))

    def L(v):
        return table(lambda g, c: int(g == c) if c != v else Q(int(g != v), k-1))

    def D(v):
        assert k == 3
        return table(lambda g, c: int(g == v) if c == v else int(g not in (v, c)))

    use = [G, L] + ([H] if k <= 4 else []) + ([D] if k == 3 else [])
    basis = {func(v) for func in use for v in alphabet}
    result = {x: Counter({x: Q(1)}) for x in basis}
    B = Counter({G(v): Q(k-1, k) for v in alphabet})

    def add(terms):
        assert min(terms.values()) >= 0
        norm = terms.total()
        mixing = Counter({x: w/norm for x, w in terms.items() if w})
        assert set(mixing) <= basis and mixing.total() == 1
        key = table(lambda g, c: sum(p*dict(x[c]).get(U[g], 0) for x,p in mixing.items()))
        result.setdefault(key, mixing)

    add(B)
    for v in alphabet:
        add(B+Counter({G(v): d}))
    for t in (1, 2):
        for choices in combinations(alphabet, t):
            if k == 3 and t == 2:
                # The sole outside coordinate contributes one extra half-unit.
                # This normalized residual is already in the basis as D.
                continue
            if k == 5:
                terms = B.copy()
                for v in choices:
                    terms[G(v)] -= d
            else:
                x = d/(k-2)
                terms = Counter({y: a*(1-t*x) for y, a in B.items()})
                terms.update({H(v): x for v in choices})
            add(terms)
    assert len(basis) == {3: 12, 4: 12, 5: 10}[k]
    return result


def compress(row, read_tag, k):
    out = Counter()
    for (act, (tag, data)), mass in row.items():
        if tag != read_tag:
            out[act, (tag, data)] += mass
        else:
            for new, p in dictionary(k)[data].items():
                out[act, (tag, new)] += mass*p
    assert min(out.values()) >= 0 and row.total() == out.total()
    return out

