"""Direct affine elimination on the 179 x 6 branches. JSON inputs only.
Run with nice -n 15 /usr/bin/python3 -IBS paper-review/rank-strata.py
"""
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Assertions required")

ROOT = Path(__file__).resolve().parents[1]
A, I = range(5), range(1, 5)
X = tuple(combinations_with_replacement(A, 4))
Y = tuple(combinations_with_replacement(A, 5))
EXT = [[(c, Y.index(tuple(sorted((*x, c))))) for c in A] for x in X]
PAIRS = tuple(combinations(I, 2))


def unique(pairs):
    ans = dict(pairs)
    assert len(ans) == len(pairs)
    return ans


def load(path):
    raw = (ROOT / path).read_bytes()
    print(sha256(raw).hexdigest(), path)
    return json.loads(raw, object_pairs_hook=unique)


def parts(row, prefix=""):
    ans = [row[prefix + "skip"], *row[prefix + "read"]]
    assert len(ans) == 6
    return ans


def add(d, r, u=F(1)):
    for k, v in r.items():
        w = d.get(k, 0) + u*v
        if w:
            d[k] = w
        else:
            d.pop(k, None)


# Affine forms have basis 1, p1-1/4, p2-1/4, p3-1/4, q1-1/4, q2-1/4, q3-1/4.
def low(d):
    ans = d.get(0, F(0))
    for z in (1, 4):
        a = [d.get(j, F(0)) for j in range(z, z+3)] + [F(0)]
        ans += min(a) - sum(a)/4
    return ans


def augment(r, verify):
    for j, cols in enumerate(EXT):
        vs = [r.get(k, {}) for k in cols]
        if not all(vs):
            assert (5, j) not in r
            continue
        best = min(vs, key=lambda a: a[0])
        for v in vs:
            diff = dict(v)
            add(diff, best, -1)
            assert low(diff) >= 0
        if verify:
            assert r[5, j] == best
        else:
            r[5, j] = best


def create(n, ref):
    doc = load(f"constrained/affine{n}.json")
    first, middle, last = doc["layers"]
    assert doc["k"] == 5 and first == ref and len(middle) == 179 and len(last) == n
    assert {int(k) for row in first for y in parts(row, "next_")
            for k, w in y.items() if F(w) > 0} == set(range(179))
    axis = {}
    for k, i, c, t, *a in load(f"constrained/affine{n}-axes.json"):
        u, v = tuple(map(F, a[:4])), tuple(map(F, a[4:]))
        assert len(a) == 8 and not sum(u) and not sum(v)
        assert (k, i, c, t) not in axis
        axis[k, i, c, t] = [x[j]-x[3] for x in (u, v) for j in range(3)]

    def linear(k, i, c, t, x):
        assert str(int(t)) == t and (0 <= int(t) < (126 if k else n))
        d = axis.pop((k, i, c, int(t)), ())
        a = {0: F(x)} | {j: u for j, u in enumerate(d, 1) if u}
        assert a[0] > 0 and low(a) >= 0
        return a

    terminal = []
    for i, row in enumerate(last):
        r = {(c, int(t)): linear(1, i, c, t, m)
             for c, y in enumerate(parts(row), -1) for t, m in y.items()}
        for b in A:
            total = {}
            for (c, t), a in r.items():
                assert c == -1 or c in Y[t]
                if c in (-1, b):
                    add(total, a)
            assert total == {0: 1}
        augment(r, False)
        terminal.append(r)

    ans = {}
    for i, row in enumerate(middle):
        for b, y in enumerate(parts(row, "next_"), -1):
            r, mass = defaultdict(dict), {}
            for t, m in y.items():
                a = linear(0, i, b, t, m)
                add(mass, a)
                for k, v in terminal[int(t)].items():
                    assert len(a) == 1 or len(v) == 1
                    if len(a) == 1:
                        add(r[k], v, a[0])
                    else:
                        add(r[k], a, v[0])
            assert mass == ({0: sum(map(F, parts(row)[b+1].values()))} if y else {})
            assert y or not parts(row)[b+1]
            augment(r, True)
            ans[i, b] = dict(r)
    assert not axis and len(ans) == 1074 and sum(map(bool, ans.values())) == 1049
    return ans


def echelon(rows):
    basis = {}
    for x in rows:
        r = x.copy()
        while r:
            k = min(r)
            if k not in basis:
                basis[k] = {c: y/r[k] for c, y in r.items()}
                break
            add(r, basis[k], -r[k])
    return basis


def quotient(rows):
    moving = {i for i, r in rows.items() if any(len(x)>1 for x in r.values())}
    base = echelon({k: v[0] for k, v in row.items()}
                   for i, row in rows.items() if i not in moving)
    assert len(moving) == 32 and len(base) == 176
    reduced = {}
    for i in sorted(moving):
        r = {k: v.copy() for k, v in rows[i].items()}
        for p in sorted(base):
            v = r.pop(p, None)
            if v:
                for k, u in base[p].items():
                    if k != p:
                        add(r.setdefault(k, {}), v, -u)
                        if not r[k]:
                            del r[k]
        assert not base.keys() & r.keys()
        reduced[i] = r
    return reduced


def eliminate(red):
    # Seven linear functionals remain independent and constant after quotienting.
    tests = [[(c, Y.index(tuple(sorted((*I, c)))))] for c in range(1, 4)]
    tests += [[(5, X.index(tuple(I)))]]
    tests += [[(c, Y.index(tuple(sorted((0, 0, i, j, c))))) for i, j in PAIRS]
              for c in range(1, 4)]
    pivots = []
    for ks in tests:
        values = {}
        for i, r in red.items():
            val = {}
            for k in ks:
                add(val, r.get(k, {}))
            assert not set(val) - {0}
            if val:
                values[i] = val[0]
        p = min(values)
        pivots.append(p)
        r = red.pop(p)
        for i, v in values.items():
            if i != p:
                for k, a in r.items():
                    dest = red[i].setdefault(k, {})
                    add(dest, a, -v/values[p])
                    if not dest:
                        del red[i][k]
    print("PASS 176 fixed dimensions + 7 constant pivots", pivots)
    return red


def normalized(red):
    labels = {(5, X.index((0, 0, 0, i))): (i,) for i in I}
    labels.update({(5, X.index((0, 0, i, j))): (i, j) for i, j in PAIRS})
    cols = defaultdict(dict)
    for i, r in red.items():
        assert set(r) <= set(labels)
        for k, v in r.items():
            idx = labels[k]
            z = 4 if len(idx) == 1 else 1
            base = F(1) - F(len(idx), 4)
            expected = {0: base}
            for h in range(3):
                d = F(int(4 in idx) - int(h+1 in idx))
                if d:
                    expected[z+h] = d
            assert v[0] and v == {j: a*v[0]/base for j, a in expected.items()}
            cols[idx][i] = v[0]/base
    assert len(cols) == 10 and len(echelon(cols.values())) == 8
    for a, b, c, d in ((1, 2, 3, 4), (1, 3, 2, 4)):
        rem = {}
        for e, t in (((a, b), 1), ((c, d), 1), ((a, d), -1), ((b, c), -1)):
            add(rem, cols[tuple(sorted(e))], t)
        assert not rem
    print("PASS 10 factored columns of rank 8 with two matching-sum relations")
    for s in range(1, 5):
        for T in combinations(I, s):
            for m in (1, 2):
                live = [r for k, r in cols.items() if len(k) == m and set(T)-set(k)]
                assert len(echelon(live)) == 4 - (s == 1)
    print("PASS ranks of both column families on all nonempty supports")


if __name__ == "__main__":
    ref = load("exact/data/machine179.json")["layers"][0]
    rows = create(197, ref)
    assert rows == create(201, ref)
    print("PASS all 179 states reachable, 1049 positive branches, equal maximal laws")
    normalized(eliminate(quotient(rows)))
