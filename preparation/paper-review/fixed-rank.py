"""Exact certificate for the 1,021-branch subproblem. See fixed-rank.ru.md.

Run with nice -n 15 /usr/bin/python3 -IBS paper-review/fixed-rank.py
Reads only affine197.json and affine197-axes.json. No solver or file writes.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement, permutations
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions required")

ROOT = Path(__file__).resolve().parents[1] / "constrained"
A, I = tuple(range(5)), tuple(range(1, 5))
X = tuple(combinations_with_replacement(A, 4))
Y = tuple(combinations_with_replacement(A, 5))
EXT = {v: [(c, Y.index(tuple(sorted((*v, c))))) for c in A] for v in X}
U = {tuple(j for j in A if i != j): i for i in A}
# (-2,t) = common, (-1,t) = skip, (c,i) = residual read c with old U_i.
S = (-1, Y.index(A))
DIAG = {(i, i) for i in A}


def unique(pairs):
    out = dict(pairs)
    assert len(out) == len(pairs)
    return out


def load(name):
    data = (ROOT / name).read_bytes()
    print(sha256(data).hexdigest(), name)
    return json.loads(data, object_pairs_hook=unique)


def decode(row, prefix, size):
    parts = [row[prefix + "skip"], *row[prefix + "read"]]
    assert len(parts) == 6
    out = {}
    for c, part in enumerate(parts, -1):
        for key, x in part.items():
            t = int(key)
            assert str(t) == key and 0 <= t < size and Q(x) > 0
            out[c, t] = Q(x)
    return out


def split(row):
    """Split using the actual five-way minimum at every old histogram."""
    assert all(c == -1 or c in Y[t] for c, t in row)
    out = {(-1, t): x for (c, t), x in row.items() if c == -1}
    for t, v in enumerate(X):
        cols = EXT[v]
        m = min(row.get(k, 0) for k in cols)
        if m:
            out[-2, t] = m
        for c, y in cols:
            d = row.get((c, y), 0) - m
            if d:
                assert d > 0 and v in U
                out[c, U[v]] = d
    return out


def mix(rows, weights):
    out = Counter()
    for j, w in weights.items():
        assert w > 0
        for k, x in rows[j].items():
            out[k] += w*x
    return dict(out)


def rank(rows):
    pivots = {}
    for row in rows:
        rem = dict(row)
        while rem:
            col = min(rem)
            a = rem[col]
            if col not in pivots:
                pivots[col] = {k: x/a for k, x in rem.items()}
                break
            for k, x in pivots[col].items():
                v = rem.get(k, 0) - a*x
                if v:
                    rem[k] = v
                else:
                    rem.pop(k, None)
    return len(pivots)


def flex(row):
    return {k: x for k, x in row.items() if k[0] >= 0}


def data():
    doc = load("affine197.json")
    first, middle, last = doc["layers"]
    assert doc["k"] == 5 and list(map(len, doc["layers"])) == [126, 179, 197]
    assert {t for r in first for _, t in decode(r, "next_", 179)} == set(range(179))
    z = [decode(r, "", 126) for r in last[:177]]
    for r in z:
        for c in A:
            assert sum(x for (a, t), x in r.items() if a in (-1, c)) == 1
    atoms = list(map(split, z))
    assert rank(atoms) == 176
    tx = {}
    for i, r in enumerate(middle):
        nxt, stop = decode(r, "next_", 197), decode(r, "", 126)
        for b in (-1, *A):
            v = {t: x for (j, t), x in nxt.items() if j == b}
            assert sum(v.values()) == sum(x for (j, t), x in stop.items() if j == b)
            if v:
                tx[i, b] = v
    fixed = {k: v for k, v in tx.items() if max(v) < 177}
    assert (len(tx), len(fixed)) == (1049, 1021)
    axes = {}
    for tag, i, c, t, *entries in load("affine197-axes.json"):
        if tag == 1:
            assert 177 <= i < 197
            continue
        assert tag == 0 and t in fixed[i, c] and 126 <= t <= 131
        q = tuple(map(Q, entries))
        assert len(q) == 8 and sum(q[:4]) == 0 and not any(q[4:])
        assert fixed[i, c][t] + min(q[:4]) >= 0
        vals = axes.setdefault((i, c), {})
        assert t not in vals
        vals[t] = q
    assert set(axes) == {(i, -1) for i in (21, 27, 34, 45)}
    for k, delta in axes.items():
        assert all(not flex(atoms[t]) for t in fixed[k])
        assert all(sum(a) == 0 for a in zip(*delta.values()))
    # Maximality on every branch. For the four moving branches, every atom
    # involved has zero residual, so the equality persists under reweighting.
    frozen = {}
    for k, v in fixed.items():
        branch = split(mix(z, v))
        assert branch == mix(atoms, v)
        if k not in axes:
            frozen[k] = branch
    assert len(frozen) == 1017 and rank(frozen.values()) == 176
    print("PASS 1021 branches use 177 fixed states. 1017 constant rows have rank 176.")
    return frozen


def model(i, a, b):
    """Normalized residual. Rows c, columns missing letters j."""
    f = {}
    for c in A:
        if c:
            f[c, 0] = a if c == i else b
        for j in I:
            if j != i and j != c:
                f[c, j] = Q(1, 3) if not c else (1-a)/3 if c == i else (1-b)/2
    return {k: x for k, x in f.items() if x}


def check(frozen):
    zero = [r for r in frozen.values() if S not in r]
    pure = [r for r in zero if not flex(r)]
    diagonal = [{k: v for k, v in r.items() if k in DIAG} for r in zero]
    assert (len(zero), rank(zero)) == (955, 175)
    assert (len(pure), rank(pure)) == (922, 160)
    assert rank(diagonal) == 4
    print("PASS S=0 rank 175, including 160 pure dimensions and 4 diagonal ones.")

    C = [(61, 4), (70, 4), (74, 4), (77, 3)]
    D = [(134, -1), (136, -1), (138, -1), (140, -1)]
    E = [(75, i) for i in I]
    assert set.intersection(*(set(frozen[k]) for k in C)) == {S}
    assert all(S not in frozen[k] for k in D + E)
    groups = [(C, Q(0), Q(0), 246), (D, Q(0), Q(1, 6), 42),
              (E, Q(1, 4), Q(1, 2), 28)]
    rows = []
    relation = Counter()
    for (keys, a, b, norm), coef in zip(groups, (5, -7, 2)):
        for i, k in zip(I, keys):
            row = {t: norm*x for t, x in flex(frozen[k]).items()}
            assert row == model(i, a, b)
            assert not DIAG.intersection(row) and all(j != i for c, j in row)
            rows.append(row)
            for t, x in row.items():
                relation[t] += coef*x
            r = Counter(row)
            for u, v, h in permutations(I, 3):
                assert r[u, 0] - r[v, 0] == (3*(r[v, u] - r[u, v])
                                             - 2*(r[h, u] - r[h, v]))
    assert len(rows) == 12 and rank(rows) == 11 and not any(relation.values())
    print("PASS C supports meet only at S. The 12 residual rows have rank 11.")
    print("PASS 5 sum(C) + 2 sum(E) = 7 sum(D), all zero patterns and identities.")
    print("Certified minimum 177 via the argument in fixed-rank.ru.md.")


if __name__ == "__main__":
    check(data())
