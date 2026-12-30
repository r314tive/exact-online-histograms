"""Independent exact check. Run from pointwise with
nice -n 15 /usr/bin/python3 -IBS paper-review/rank-certificate.py
Reads only the two affine tables and the literal arrays from Separation.lean.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import platform
import re

if not __debug__:
    raise SystemExit("Assertions required")
ROOT = Path(__file__).resolve().parents[1]
C = range(5)
I = frozenset(range(1, 5))
BRANCHES = [(75, c) for c in C] + [(s, -1) for s in (134, 136, 138, 140)]
BRANCHES += [(119, 2), (129, 1), (132, 1)]


def read(name):
    raw = (ROOT / name).read_bytes()
    print(sha256(raw).hexdigest(), name)
    return raw.decode("utf-8")


def unique(pairs):
    out = dict(pairs)
    assert len(out) == len(pairs)
    return out


def reconstruct():
    # Build lexicographic histogram IDs independently from ordered words.
    hist = lambda word: tuple(sorted(word))
    old = sorted(set(map(hist, product(C, repeat=4))))
    ids = {w: str(i) for i, w in enumerate(sorted(set(map(hist, product(C, repeat=5)))))}
    U = [tuple(x for x in C if x != j) for j in C]
    table = json.loads(read("constrained/affine197.json"), object_pairs_hook=unique, parse_float=Q)
    axes = json.loads(read("constrained/affine197-axes.json"), parse_float=Q)
    _, middle, final = table["layers"]
    assert table["k"] == 5 and (len(middle), len(final), len(ids)) == (179, 197, 126)
    assert all(t in (0, 1) for t, *_ in axes)
    assert not set(BRANCHES) & {(s, b) for t, s, b, *_ in axes if t == 0}
    variable = {s for t, s, *_ in axes if t == 1}
    A = []
    for (s, b), scale in zip(BRANCHES, [336]*5 + [504]*4 + [6048]*3):
        path = middle[s]["next_skip"] if b < 0 else middle[s]["next_read"][b]
        terms = [(Q(weight), final[int(k)]) for k, weight in path.items()]
        assert terms and not variable.intersection(map(int, path))
        assert all(w > 0 and ids[tuple(C)] not in row["skip"] for w, row in terms)
        vals = [0]*25
        for v in old:
            amounts = [sum(w*Q(row["read"][c].get(ids[hist(v+(c,))], 0))
                           for w, row in terms) for c in C]
            base = min(amounts)
            assert base >= 0
            for c, x in enumerate(amounts):
                if x > base:
                    assert v in U and U[c] != v
                    z = scale*(x-base)
                    assert z.denominator == 1
                    vals[5*c+U.index(v)] = int(z)
        A.append(vals)
    assert len(A) == 12
    return A


def ranks(A):
    # Different 11 by 11 minor from the one used by the Lean witness.
    rows = tuple(i for i in range(12) if i != 4)
    cols = (23, 22, 21, 20, 19, 17, 14, 9, 4, 3, 2)

    @lru_cache(None)
    def det(js):
        if not js:
            return 1
        row = A[rows[len(rows)-len(js)]]
        return sum((-1)**k*row[j]*det(js[:k]+js[k+1:])
                   for k, j in enumerate(js) if row[j])

    assert det(cols) == 48
    source = read("lean/Separation.lean")

    def get(name):
        expr, = re.findall(r"^def " + name + r" : [^\n]+? :=\s*(.*?)(?=\n\ndef |\n-- END EXACT DATA)",
                           source, re.M | re.S)
        return literal_eval(expr.replace("![", "["))

    assert get("block") == A
    w, V, probes = get("coeff"), get("dual"), get("probe")
    assert w == [20]+[2]*4+[-7]*4+[0]*3
    assert all(sum(a*b for a, b in zip(w, col)) == 0 for col in zip(*A))
    assert get("scale") == 60 and len(V) == 25 and all(len(r) == 11 for r in V)
    assert all(sum(r[k]*V[k][j] for k in range(25)) == 60*(i == j)
               for i, r in enumerate(A[1:]) for j in range(11))
    assert A[1][5] == 3 and [d for d, z in enumerate(w) if z < 0 and A[d][5]] == [6, 7, 8]
    for d in (6, 7, 8):
        p = probes[d]
        assert len(p) == 25
        assert all(sum(x*y for x, y in zip(row, p)) == 0 for row in A)
        # On the common support the right relation is exactly the unit vector.
        assert all(p[j] == (j == 5) for j in range(25) if A[1][j] and A[d][j])
    print("PASS 300 entries, det=48 without E4, left relation, 60I, three separating forms")


def maximal(A):
    # Start with every nonempty row subset, take all possible columns,
    # then keep it only if no additional row can be included.
    masks = [sum((x > 0) << j for j, x in enumerate(row)) for row in A]
    for chosen in range(1, 1 << 12):
        cols = (1 << 25)-1
        for i, m in enumerate(masks):
            if chosen >> i & 1:
                cols &= m
        if cols and sum(((m & cols) == cols) << i for i, m in enumerate(masks)) == chosen:
            yield frozenset((i, j) for i in range(12) if chosen >> i & 1
                            for j in range(25) if cols >> j & 1)


def size(mask):
    return bin(mask).count("1")


def minimal(constraints):
    # A smaller set of alternatives with the same demand implies the larger one.
    out = []
    for m in sorted(set(constraints), key=lambda x: (size(x), x)):
        if not any((o & m) == o for o in out):
            out.append(m)
    return out


def search(req, pool, f=0, left=7):
    """Stop at a cover. This visits every inclusion-minimal cover up to size 7."""
    if not req:
        yield f
    elif left:
        todo = min((m & pool for m in req), key=size)
        while todo:
            bit = todo & -todo
            # This branch uses bit, and excludes all earlier choices for this demand.
            todo ^= bit
            pool ^= bit
            yield from search([m for m in req if not m & bit], pool, f | bit, left-1)


def covers(A):
    rec = list(maximal(A))
    cells = [(i, j) for i, row in enumerate(A) for j, v in enumerate(row) if v]
    assert len(rec) == 95 and len(cells) == 200 and set().union(*rec) == set(cells)
    pool = (1 << len(rec))-1
    options = {x: sum(1 << k for k, r in enumerate(rec) if x in r) for x in cells}
    pairs = Counter()
    for x, y in combinations(cells, 2):
        (i, j), (k, l) = x, y
        if A[i][j]*A[k][l] > A[i][l]*A[k][j]:
            pairs[options[x] | options[y]] += 1
    one, two = minimal(options.values()), minimal(pairs)
    assert (sum(pairs.values()), len(pairs), len(one), len(two)) == (10204, 1281, 32, 364)
    six, seven = {}, set()
    for f in search(one, pool):
        n = size(f)
        assert n >= 6
        if n == 6:
            assert f not in six and all(f & opt for opt in options.values())
            must, bad = pool, 0
            for opt, count in pairs.items():
                if size(f & opt) == 1:
                    must &= opt
                    bad += count
            # Even a repeated seventh rectangle cannot hit every bad pair.
            assert must == 0
            six[f] = bad
        elif all((m := f & opt) and m & (m-1) for opt in two):
            assert n == 7 and all(f & opt for opt in options.values())
            assert min(size(f & u) for u in pairs) == 2
            seven.add(f)
    assert (len(six), min(six.values()), max(six.values()), len(seven)) == (1596, 82, 339, 3)
    print("PASS 95 maximal rectangles, 200 cells, 10204 strict pairs")
    print("PASS 1596 six-covers, 82 to 339 failed pairs, no one-rectangle extension")

    # Identify the seven-covers only after having found them without type assumptions.
    def kind(r):
        cols = {j for _, j in r}
        return frozenset(I & cols), frozenset(i for i in I if 5*i in cols)

    actual = {frozenset(kind(r) for i, r in enumerate(rec) if f >> i & 1) for f in seven}
    want = set()
    for i in (2, 3, 4):
        u = frozenset((1, i))
        v = I-u
        a = {(u, frozenset()), (v, frozenset()), (frozenset(), I)}
        a.update((p, p) for x in u for y in v for p in (frozenset((x, y)),))
        want.add(frozenset(a))
    assert actual == want
    print("PASS 3 refined seven-covers by maximal rectangles, one for each 2+2 split")


if __name__ == "__main__":
    print(platform.system(), platform.release(), platform.machine(), platform.python_version())
    block = reconstruct()
    ranks(block)
    covers(block)
