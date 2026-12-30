"""Common routing on any subfamily of affine197. Exact finite checks only.
Run from pointwise with nice -n 15 /usr/bin/python3 -IBS paper-review/family-price.py.
The separate 37-label argument is in label-audit.ru.md. No project imports.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import platform

if not __debug__:
    raise SystemExit("Assertions required")

ROOT = Path(__file__).resolve().parents[1] / "constrained"
C = tuple(range(5))
I = C[1:]
SK, P = -1, -2
WORDS = tuple(map("".join, combinations_with_replacement("01234", 5)))
B = dict(zip(I, [(k, SK) for k in (45, 34, 27, 21)]))
A = dict(zip(I, [(k, 0) for k in (153, 113, 110, 108)]))
U = {i: "01234".replace(str(i), "") for i in I}
s = {i: (SK, "0"+U[i]) for i in I}
E = {i: {j: (P, "0"+U[i].replace(str(j), "")) for j in I if j != i} for i in I}
H = {i: {s[i], (P, U[i]), *E[i].values()} for i in I}


def unique(pairs):
    d = dict(pairs)
    assert len(d) == len(pairs)
    return d


def load(name):
    data = (ROOT / name).read_bytes()
    print(sha256(data).hexdigest(), name)
    return json.loads(data, object_pairs_hook=unique, parse_float=Q)


def decode(row, prefix, n):
    blocks = [row[prefix + "skip"], *row[prefix + "read"]]
    assert len(blocks) == 6
    v = Counter()
    for c, block in enumerate(blocks, SK):
        for k, x in block.items():
            t = int(k)
            assert str(t) == k and 0 <= t < n and Q(x) > 0
            v[c, t] = Q(x)
    return v


def normalized(v):
    assert all(x > 0 for x in v.values())
    for c in C:
        assert sum(x for (b, t), x in v.items() if b in (SK, P, c)) == 1


def split(v):
    """Use old words as keys. Store skip, maximal preparation and residual reads."""
    normalized(v)
    out = Counter()
    for (c, t), x in v.items():
        w = WORDS[t]
        if c != SK:
            assert str(c) in w
            w = w.replace(str(c), "", 1)
        out[c, w] += x
    for w in {w for (c, w) in out if c == 0}:
        common = min(out[c, w] for c in C)
        if common:
            out[P, w] = common
            for c in C:
                out[c, w] -= common
    normalized(+out)
    return +out


def pure(v):
    return (SK, "01234") not in v and all(c < 0 for c, _ in v)


def mix(route, laws):
    v = Counter()
    for t, z in route.items():
        assert z > 0
        for h, x in laws[t].items():
            v[h] += z*x
    return v


def rank(rows):
    basis = {}
    for row in rows:
        rem = {c: x for c, x in row.items() if x}
        while rem:
            col = min(rem)
            a = rem[col]
            if col not in basis:
                basis[col] = {c: x/a for c, x in rem.items()}
                break
            for c, x in basis[col].items():
                rem[c] = rem.get(c, 0) - a*x
                if not rem[c]:
                    del rem[c]
    return len(basis)


def predicted(i, p):
    b = {s[i]: Q(3, 23), (P, U[i]): Q(1, 23)}
    for j, edge in E[i].items():
        b[edge] = Q(9 - p[i] - 3*p[j], 138)
    assert min(b.values()) >= Q(1, 23) and sum(b.values()) == Q(8, 23)
    return b


def check_clones(routes, laws, rows):
    # Cover every choice of rows to freeze. Each dedicated label is already pure.
    for mask in range(16):
        extra = []
        for i in I:
            if mask & (1 << (i-1)):
                row = rows[B[i]]
                total = Q(8, 23)
                v = {h: x/total for h, x in row.items()}
                normalized(v)
                assert pure(v)
                extra.append(v)
                route = {len(laws) + len(extra) - 1: total}
            else:
                route = routes[B[i]]
            assert mix(route, laws + extra) == rows[B[i]]
        assert len(extra) == bin(mask).count("1")


def data():
    doc = load("affine197.json")
    axes = load("affine197-axes.json")
    assert doc["k"] == 5 and list(map(len, doc["layers"])) == [126, 179, 197]
    first, middle, last = doc["layers"]
    assert {t for r in first for _, t in decode(r, "next_", 179)} == set(range(179))
    layers = [[decode(r, "next_", 197) for r in middle],
              [decode(r, "", 126) for r in last]]
    coef = {}
    for l, k, c, t, *entries in axes:
        assert l in (0, 1) and 0 <= k < len(layers[l]) and (c, t) in layers[l][k]
        assert (l, k, c, t) not in coef
        z = tuple(map(Q, entries))
        assert len(z) == 8 and sum(z[:4]) == sum(z[4:]) == 0
        if not l:
            assert (k, c) in B.values() and 126 <= t <= 131 and not any(z[4:])
        coef[l, k, c, t] = z
    assert len(coef) == 396
    changing = {k for l, k, c, t in coef if l}
    assert changing == set(range(177, 197))
    assert {t for l, k, c, t in coef if not l}.isdisjoint(changing)
    seen = {}
    pure_base = None
    samples = {}
    for a, b in product(I, repeat=2):
        paths, answers = ([r.copy() for r in level] for level in layers)
        for (l, k, c, t), z in coef.items():
            row = (paths, answers)[l][k]
            row[c, t] += z[a-1] + z[3+b]
            assert row[c, t] >= 0
            if not row[c, t]:
                del row[c, t]
        laws = [split(r) for r in answers]
        routes = {}
        for k, path in enumerate(paths):
            normalized(path)
            mid = decode(middle[k], "", 126)
            normalized(mid)
            for c in (SK, *C):
                tr = {t: y for (j, t), y in path.items() if j == c}
                assert sum(tr.values()) == sum(y for (j, t), y in mid.items() if j == c)
                if tr:
                    routes[k, c] = tr
        assert len(routes) == 1049
        rows = {k: mix(tr, laws) for k, tr in routes.items()}
        for name, row in [*enumerate(laws), *rows.items()]:
            seen.setdefault(name, set()).update(row)
        clean = {k: r for k, r in rows.items() if pure(r)}
        assert len(clean) == 926
        p = {i: int(i == a) for i in I}
        for i in I:
            assert clean.pop(B[i]) == predicted(i, p)
            assert rows[A[i]] == {s[i]: Q(17, 55), (P, U[i]): Q(38, 55)}
            # Each variable transition weight equals its own edge coordinate.
            assert len(routes[B[i]]) == 5
            variable = {t for l, k, c, t in coef if not l and (k, c) == B[i]}
            assert len(variable) == 3
            for edge in E[i].values():
                t, = [t for t in routes[B[i]] if laws[t] == {edge: Q(1)}]
                assert t in variable and routes[B[i]][t] == rows[B[i]][edge]
        if pure_base is None:
            pure_base = clean
        assert clean == pure_base
        samples[a, b] = [rows[B[i]] for i in I]
        check_clones(routes, laws, rows)
    # A common missing input at each old word gives maximal preparation everywhere.
    for supp in seen.values():
        for c, w in supp:
            if c == 0:
                assert any((j, w) not in supp for j in I)
    print("PASS 16 vertices, 1049 branches, 926 pure, 922 constant, 16 clone masks.")
    return pure_base, samples


def check(base, samples):
    for i, j in combinations(I, 2):
        assert H[i] & H[j] == {E[i][j]} == {E[j][i]}
    R = {k: r for k, r in base.items() if all(len(H[i].intersection(r)) <= 1 for i in I)}
    assert len(R) == 830 and rank(R.values()) == 156
    assert all(not set(s.values()).intersection(r) for r in R.values())
    core = [*R.values(), *(base[k] for k in A.values())]
    assert rank(core) == rank(base.values()) == 160
    assert all(not set(E[i].values()).intersection(base[k]) for k in A.values() for i in I)
    print("PASS 830 rows R of rank 156, R plus 4 anchors of rank 160, all intersections.")
    # Ordinary rank can miss one required extra label even on a two-point family.
    for u, v in combinations(samples, 2):
        changed = sum(x != y for x, y in zip(samples[u], samples[v]))
        assert changed == (0 if u[0] == v[0] else 4)
    for u, v, d in [((1, 1), (1, 2), 0), ((1, 1), (2, 1), 4)]:
        def join(x, y):
            return {(i, c, w): a for i, z in enumerate([x, y]) for (c, w), a in z.items()}
        joined = [join(x, x) for x in base.values()]
        joined += [join(x, y) for x, y in zip(samples[u], samples[v])]
        assert rank(joined) == (163 if d else 160)
    center = {i: Q(1, 4) for i in I}
    assert sum(predicted(i, center) != r for i, r in zip(I, samples[1, 1])) == 3
    print("PASS d=0,3,4 examples. Two p vertices give ordinary rank 163 but d=4.")


if __name__ == "__main__":
    print(platform.system(), platform.release(), platform.machine(), platform.python_version())
    check(*data())
