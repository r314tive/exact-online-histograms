"""Two-point certificate for the price of changing the seventh-step routes.

From pointwise: nice -n 15 /usr/bin/python3 -IBS paper-review/route-audit.py
Uses only the two affine197 JSON files and rational arithmetic.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path
import json
import platform

if not __debug__:
    raise SystemExit("Assertions required")

ROOT = Path(__file__).resolve().parents[1] / "constrained"
A = tuple(range(5))
I = A[1:]
BR = (-1,) + A
Y = tuple(combinations_with_replacement(A, 5))
U = {i: tuple(x for x in A if x != i) for i in A}
INV = {v: i for i, v in U.items()}
# A row has keys (-1, skip answer), (-2, prepared old word), (c, residual old word).
S = (-1, A)
K = {1: 45, 2: 34, 3: 27, 4: 21}
MOVES = tuple((k, -1) for k in K.values())
PLUS = (Q(1, 2), Q(1, 2), 0, 0)
MINUS = PLUS[::-1]
CENTER = (Q(1, 4),) * 4
VERT = [tuple(int(i == j) for j in I) for i in I]


def unique(pairs):
    out = dict(pairs)
    assert len(out) == len(pairs)
    return out


def load(name):
    raw = (ROOT / name).read_bytes()
    print(sha256(raw).hexdigest(), name)
    return json.loads(raw, object_pairs_hook=unique, parse_float=Q)


def rank(rows):
    basis = {}
    for row in sorted(rows, key=len):
        v = {k: x for k, x in row.items() if x}
        while v:
            c = min(v)
            a = v[c]
            if c not in basis:
                basis[c] = {k: w/a for k, w in v.items()}
                break
            for k, r in basis[c].items():
                x = v.get(k, 0) - a*r
                if x:
                    v[k] = x
                else:
                    v.pop(k, None)
    return len(basis)


def difference(x, y):
    return {k: x.get(k, 0) - y.get(k, 0) for k in x.keys() | y.keys()
            if x.get(k, 0) != y.get(k, 0)}


def mix(route, final):
    out = Counter()
    for t, w in route.items():
        for k, x in final[t].items():
            out[k] += w*x
    return +out


def split(raw):
    # The incoming symbol c is removed from the corresponding read answer.
    r = Counter()
    for (c, t), x in raw.items():
        assert x >= 0
        y = list(Y[t])
        if c != -1:
            y.remove(c)
        r[c, tuple(y)] += x
    for v in {v for c, v in r if c >= 0}:
        m = min(r[c, v] for c in A)
        if m:
            r[-2, v] = m
            for c in A:
                r[c, v] -= m
    assert min(r.values(), default=0) >= 0
    return +r


def parts(row, prefix, n):
    blocks = [row[prefix + "skip"], *row[prefix + "read"]]
    assert len(blocks) == 6
    out = {}
    for b, block in zip(BR, blocks):
        out[b] = {}
        for t, w in block.items():
            assert t == str(int(t)) and 0 <= int(t) < n and Q(w) > 0
            out[b][int(t)] = Q(w)
    assert all(sum(out[-1].values()) + sum(out[c].values()) == 1 for c in A)
    return out


def uniform_weights(first):
    # Expected number of visits over the 5^6 ordered pasts, and oracle total over 5^7.
    counts, oracle = Counter(), Q(0)
    for h, row in zip(Y, first):
        mult = factorial(5) // prod(factorial(k) for k in Counter(h).values())
        paths = parts(row, "next_", 179)
        for a in A:
            for j in (-1, a):
                for i, m in paths[j].items():
                    counts[i] += mult*m
            for b in A:
                z = Counter(h + (a, b))
                f = min(prod(z[j] for j in U[i]) for i in A)
                oracle += mult*Q(35-5*f, 56)
    assert set(counts) == set(range(179)) and sum(counts.values()) == 5**6
    assert min(counts.values()) > 0
    weights = {(i, b): x*(5 if b == -1 else 1) for i, x in counts.items() for b in BR}
    return weights, oracle


def inputs():
    doc = load("affine197.json")
    assert doc["k"] == 5 and list(map(len, doc["layers"])) == [126, 179, 197]
    first, middle, last = doc["layers"]
    paths, masses, answers = {}, {}, []
    for i, row in enumerate(middle):
        stop, trans = parts(row, "", 126), parts(row, "next_", 197)
        for b in BR:
            masses[i, b] = sum(stop[b].values())
            paths[i, b] = trans[b]
            assert sum(trans[b].values()) == masses[i, b]
    for row in last:
        answers.append({(c, t): x for c, v in parts(row, "", 126).items()
                        for t, x in v.items()})
    axes = {}
    for tag, i, c, t, *data in load("affine197-axes.json"):
        key = (tag, i, c, t)
        assert tag in (0, 1) and key not in axes and len(data) == 8
        values = tuple(map(Q, data))
        assert not sum(values[:4]) and not sum(values[4:]) and any(values)
        if tag:
            assert 177 <= i < 197 and (c, t) in answers[i]
        else:
            assert (i, c) in MOVES and t in paths[i, c] and 126 <= t <= 131
            assert not any(values[4:])
        axes[key] = values
    assert len(axes) == 396 and sum(not tag for tag, *_ in axes) == 12
    assert {i for tag, i, c, t in axes if tag} == set(range(177, 197))
    assert {k for k in paths if paths[k]} == {k for k in masses if masses[k]}
    assert sum(map(bool, paths.values())) == 1049
    for k in MOVES:
        assert max(paths[k]) < 177 and masses[k] == Q(8, 23)
    return paths, answers, masses, axes, uniform_weights(first)


def realize(base, p, q):
    paths, answers, masses, axes, (weights, oracle) = base
    T = {k: r.copy() for k, r in paths.items() if r}
    Z = [r.copy() for r in answers]
    for (tag, i, c, t), data in axes.items():
        delta = sum(x*y for x, y in zip(data, p + q))
        if tag:
            Z[i][c, t] += delta
        else:
            T[i, c][t] += delta
    for k, r in T.items():
        assert min(r.values()) > 0 and sum(r.values()) == masses[k]
    H = [split(r) for r in Z]
    for r in H:
        assert all(sum(x for (b, v), x in r.items() if b in (-2, -1, c)) == 1
                   for c in A)
    B = {}
    for k, r in T.items():
        B[k] = mix(r, H)
        assert B[k] == split(mix(r, Z))
    paid = sum(weights[k]*sum(x for (b, v), x in row.items() if b == -2)
               for k, row in B.items())
    assert (oracle - paid)/5**7 == Q(48, 15625)
    return T, H, B


def check_upper(base):
    label_support = defaultdict(set)
    branch_support = defaultdict(set)
    const_paths = {}
    for p, q in product(VERT, repeat=2):
        T, H, B = realize(base, p, q)
        for t, r in enumerate(H):
            label_support[t].update(r)
        for k, r in B.items():
            branch_support[k].update(r)
        for k in MOVES:
            w = B[k]
            assert S not in w and all(c < 0 for c, v in w)
            assert all(t < 177 for t in T[k])
            priv = {key: x*Q(23, 8) for key, x in w.items()}
            assert sum(priv.values()) == 1
            assert mix({197: Q(8, 23)}, {197: priv}) == w
        # Original 197 labels stay live even if all four branches are cloned.
        assert {t for k, r in T.items() if k not in MOVES for t in r} == set(range(197))
        for k, r in T.items():
            if k not in MOVES:
                assert r == const_paths.setdefault(k, r)
    # No old word has positive residual in all five columns of the union.
    # This proves a common minimizing input at each old word over all 16 vertices.
    for support in (*label_support.values(), *branch_support.values()):
        for c, v in support:
            if c == 0:
                assert any((h, v) not in support for h in I)
    print("PASS 16 vertices, common minima, mean 48/15625, four branch masses 8/23.")


def edge(i, j):
    return (0, 0) + tuple(x for x in I if x not in (i, j))


def selected20(B, ordinary):
    # For p+ markers in M_i and Q_i use the edges i -> f(i).
    # All markers are at incoming c=0. Only R_i has its marker inside U.
    f = {1: 2, 2: 3, 3: 1, 4: 1}
    witnesses = {}
    for i, k in K.items():
        triple = (0, 0, 0, 2 if i == 1 else 1)
        for t, v in (((k-1, -1), edge(i, f[i])), ((k-1, 0), triple),
                     ((k, 0), triple), ((k, i), edge(i, f[i])),
                     ((k, 1 + i % 4), U[i])):
            assert t not in ordinary and t not in witnesses
            w = {(a, z) for a, z in B[t] if a >= 0}
            assert B[t][0, v] > 0
            assert len({sum(B[t][c, z] for a, z in w if a == c) for c in A}) == 1
            if v in INV:
                assert any(not any((c, u) in w for u in INV) for c in A)
            witnesses[t] = w, (0, v)
    assert len(witnesses) == 20
    blocked = 0
    for (w, x), (s, y) in combinations(witnesses.values(), 2):
        if x not in s or y not in w:
            blocked += 1
        else:
            assert any(not any(a == c for a, v in w & s) for c in A)
    assert blocked == 162
    print("PASS 20 markers at p+. 162 pairs blocked by a marker and 28 by a residual cell.")


def selected12(B, zero):
    d = [(t, -1) for t in (134, 136, 138, 140)]
    e = [(75, i) for i in I]
    h = (75, 0)
    keys = [h, *d, *e, (119, 2), (129, 1), (132, 1)]
    assert set(keys) <= zero
    F = {}
    for k in keys:
        g = Counter({(c, INV[v]): x for (c, v), x in B[k].items() if c >= 0})
        assert all(c != j for c, j in g)
        for u, v, t in permutations(I, 3):
            assert (g[u, 0] - g[v, 0] ==
                    3*(g[v, u] - g[u, v]) - 2*(g[t, u] - g[t, v]))
        F[k] = g
    assert len(F) == 12 and rank(F.values()) == 11
    for coord in product(A, repeat=2):
        assert (40*F[h][coord] + 4*sum(F[k][coord] for k in e)
                == 21*sum(F[k][coord] for k in d))
    for i, j, k in zip(I, d, e):
        assert F[k][i, 0] > 0 and not F[j][i, 0]
        assert all(not F[j][c, i] and not F[k][c, i] for c in A)
    print("PASS 12 off-diagonal rows. Rank 11, relation, supports and 288 linear identities.")


def joined(B, C, keys):
    return rank({(i, a): w for i, r in enumerate((B[k], C[k])) for a, w in r.items()}
                for k in keys)


def partition5(B, fixed):
    # Even and odd source states separately suffice for exact minimizers.
    for parity, n in enumerate((465, 457)):
        group = [B[i, b] for i, b in fixed if i % 2 == parity]
        assert len(group) == n and rank(group) == 160
    # A five-way partition gives a stronger bound on off-target changes.
    override = {
        (4, 4): 4, (6, 0): 0, (6, 3): 0, (7, 0): 0, (7, 4): 0, (8, 2): 1,
        (14, 4): 3, (55, 1): 0, (84, 4): 2, (143, 3): 2, (150, 2): 0,
        (154, -1): 1, (158, 4): 3, (159, 2): 1, (165, 0): 4, (168, 4): 4,
    }
    assert set(override) <= set(fixed)
    bins = [[] for _ in A]
    for i, b in sorted(fixed):
        bins[override.get((i, b), (b-i) % 5)].append(B[i, b])
    assert sum(map(len, bins)) == 922 and all(rank(rows) == 160 for rows in bins)
    print("PASS five disjoint rank-160 sets of sizes", list(map(len, bins)))


def verify_pair(base):
    T, _, B = realize(base, PLUS, CENTER)
    V, _, C = realize(base, MINUS, CENTER)
    ordinary = {k for k in T if max(T[k]) < 177}
    assert len(ordinary) == 1021 and len(B) - len(ordinary) == 28
    assert {k for k in ordinary if B[k] != C[k]} == set(MOVES)
    assert all(v in INV for k in ordinary for c, v in B[k] if c >= 0)
    zero = {k for k in ordinary if S not in B[k]}
    pure = {k for k in zero if all(c < 0 for c, v in B[k])}
    assert len(zero) == 959 and len(pure) == 926 and set(MOVES) <= pure
    fixed = pure - set(MOVES)
    assert len(fixed) == 922 and rank(B[k] for k in fixed) == 160
    partition5(B, fixed)
    assert rank({c: x for (c, v), x in B[k].items() if c >= 0 and v == U[c]}
                for k in zero) == 4
    for group, r in ((pure, 160), (zero, 175), (ordinary, 176)):
        assert rank(B[k] for k in group) == r
        assert rank(C[k] for k in group) == r
        assert joined(B, C, group) == r + 4
        print("PASS", len(group), "branches. Individual ranks", r, "and", r,
              "and joined rank", r + 4)
    d = {i: PLUS[i-1] - MINUS[i-1] for i in I}
    D = {}
    for i, k in K.items():
        D[i] = difference(B[k, -1], C[k, -1])
        assert D[i] == {(-2, edge(i, j)): -(d[i]+3*d[j])/138 for j in I if j != i}
    assert rank(D.values()) == 4
    selected12(B, zero)
    selected20(B, ordinary)
    assert {k for k in T if T[k] != V[k]} == set(MOVES)
    # Freezing a row sends its full mass to its own new state at both points.
    for r in range(5):
        for live in combinations(MOVES, r):
            frozen = set(MOVES) - set(live)
            T1, V1 = T.copy(), V.copy()
            for label, k in enumerate(sorted(frozen), 197):
                T1[k] = V1[k] = {label: Q(8, 23)}
            assert {k for k in T1 if T1[k] != V1[k]} == set(live)
            assert rank(difference(T1[k], V1[k]) for k in pure) == r
            for paths in (T1, V1):
                assert set().union(*(row.keys() for row in paths.values())) == set(range(201-r))
        print("PASS", r, "live rows. Width", 201-r, "and difference rank", r,
              "for every choice of rows.")


if __name__ == "__main__":
    print(platform.system(), platform.release(), platform.machine(), platform.python_version())
    data = inputs()
    verify_pair(data)
    check_upper(data)
    print("PASS two-point certificate. See route-audit.ru.md for the lower bound.")
