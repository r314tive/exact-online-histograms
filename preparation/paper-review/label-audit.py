"""Independent exact check of the conditional 197-label certificate.
Run in pointwise with nice -n 15 /usr/bin/python3 -IBS paper-review/label-audit.py.
Input is restricted to the two affine197 JSONs. No solver or project imports.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, factorial, prod
from pathlib import Path
import platform

if not __debug__:
    raise SystemExit("Assertions required.")

A = tuple(range(5))
I = A[1:]
SKIP, PREP = -1, -2
BR = (SKIP,) + A
U = tuple("01234".replace(str(i), "") for i in A)
Y = tuple(map("".join, combinations_with_replacement("01234", 5)))
S = (SKIP, "01234")
D = {(i, U[i]) for i in A}
K = {1: 45, 2: 34, 3: 27, 4: 21}


def unique(pairs):
    d = dict(pairs)
    assert len(d) == len(pairs)
    return d


def load(name):
    data = (Path(__file__).resolve().parents[1] / "constrained" / name).read_bytes()
    print(sha256(data).hexdigest(), name)
    return json.loads(data, object_pairs_hook=unique, parse_float=Q)


def decode(row, nxt=0):
    """Stop keys are (skip, answer) and (input, old word). Routing keys are (branch, label)."""
    tag = "next_" if nxt else ""
    parts = [row[tag+"skip"], *row[tag+"read"]]
    out = Counter()
    assert len(parts) == 6
    for b, m in zip(BR, parts):
        for t, val in m.items():
            n = int(t)
            assert str(n) == t and 0 <= n < (nxt or len(Y)) and Q(val) > 0
            if nxt:
                key = n
            else:
                key = Y[n]
                if b != SKIP:
                    assert str(b) in key
                    key = key.replace(str(b), "", 1)
            out[b, key] = Q(val)
    return out


def masses(r):
    totals = Counter()
    for (c, _), v in r.items():
        assert v > 0 and c in BR
        totals[c] += v
    assert all(totals[c] + totals[SKIP] == 1 for c in A)
    return totals


def disintegrate(r):
    """Subtract the columnwise maximum feasible preparation."""
    rem = r.copy()
    for c, v in r:
        if c != 0:
            continue
        p = min(r[d, v] for d in A)
        if p:
            rem[PREP, v] = p
            for d in A:
                rem[d, v] -= p
    assert min(rem.values(), default=0) >= 0
    return +rem


def prepared(r):
    return sum(value for (a, v), value in r.items() if a == PREP)


def flex(r):
    return Counter({k: w for k, w in r.items() if k[0] in A})


def verify_support(keys):
    """There is no old word positive at every c, even in the union of vertex supports."""
    assert not any(c == 0 and all((d, v) in keys for d in I) for c, v in keys)


def mix(rows, weights):
    out = Counter()
    for i, t in weights.items():
        assert t > 0
        for key, x in rows[i].items():
            out[key] += x * t
    return out


def rank(rows):
    # Sparse rational elimination, largest coordinate first.
    basis = {}
    for r in rows:
        rem = {k: v for k, v in r.items() if v}
        while rem:
            p = max(rem)
            a = rem[p]
            if p not in basis:
                basis[p] = {k: v/a for k, v in rem.items()}
                break
            for k, v in basis[p].items():
                rem[k] = rem.get(k, 0) - a*v
                if not rem[k]:
                    del rem[k]
    return len(basis)


@lru_cache(None)
def law(past):
    """Direct subsets of old positions. Propagate a common skip before a read."""
    n = len(past) + 1
    den = comb(n, 5)
    skips = Counter(map("".join, combinations(past, 5)))
    reads = Counter(map("".join, combinations(past, 4)))
    common = min(reads[v] for v in U)
    skips["01234"] += common
    stop = Counter({(SKIP, v): Q(t, den) for v, t in skips.items() if t})
    for c in A:
        for v, t in reads.items():
            val = t - common * (v == U[c])
            if val:
                stop[c, v] = Q(val, den)
    return stop, Q(sum(reads.values()) - 5*common, den)


def histories(first, middle):
    watchers = defaultdict(int)
    reach = Counter()
    for w, row in zip(Y, first):
        stop, trans = decode(row), decode(row, 179)
        assert masses(stop) == masses(trans)
        want, paid = law(w)
        assert want == stop and prepared(disintegrate(stop)) == paid
        count = factorial(5) // prod(factorial(k) for k in Counter(w).values())
        for a in A:
            mu = Counter()
            for (j, i), t in trans.items():
                if j in (SKIP, a):
                    mu[i] += t
                    reach[i] += t * count
            assert sum(mu.values()) == 1
            w6 = "".join(sorted(w + str(a)))
            want, paid = law(w6)
            assert mix(middle, mu) == want
            assert sum(t*prepared(disintegrate(middle[i])) for i, t in mu.items()) == paid
            for b in A:
                w7 = "".join(sorted(w6 + str(b)))
                watchers[w7, b, tuple(sorted(mu.items()))] += count
    assert len(reach) == 179 and min(reach.values()) > 0 and sum(reach.values()) == 5**6
    assert len(watchers) == 1070 and sum(watchers.values()) == 5**7
    return watchers


def check_history(keys, weights, table, prep):
    # Independent joint-law and mean check for all histories represented by this group.
    w7, b, mu = keys
    expected, oracle = law(w7)
    route = {(i, j): t for i, t in mu for j in (SKIP, b)}
    assert mix(table, route) == expected
    cost = oracle - sum(t * prep[k] for k, t in route.items())
    assert cost >= 0
    return weights * cost


def test_base(rows):
    """A rank-160 submatrix, four diagonal dimensions, one skip, and 12 more residuals."""
    assert len(rows) == 1017
    pure, diagonal, flat, has_s = [], [], [], []
    for key, r in rows.items():
        f = flex(r)
        assert all(v in U for _, v in f)
        diag = {k: f[k] for k in D if f[k]}
        if diag:
            assert {v for c, v in f if c == 0} == {U[0]}
        if r[S]:
            has_s.append(key)
        elif not f:
            pure.append(r)
        elif diag:
            diagonal.append(diag)
        else:
            flat.append(key)
    assert tuple(map(len, (pure, diagonal, flat, has_s))) == (922, 8, 25, 62)
    assert rank(pure) == 160 and rank(diagonal) == 4
    h = (75, 0)
    e = [(75, i) for i in I]
    d = [(132+2*i, SKIP) for i in I]
    selected = [h] + e + d + [(119, 2), (129, 1), (132, 1)]
    assert set(selected).issubset(flat)
    mats = {k: Counter({(c, U.index(v)): t for (c, v), t in flex(rows[k]).items()})
            for k in selected}
    assert rank(mats.values()) == 11
    for coord in product(A, repeat=2):
        assert (40*mats[h][coord] + 4*sum(mats[k][coord] for k in e)
                == 21*sum(mats[k][coord] for k in d))
    # Only use E_1, and D_j for j != 1 in the linear identities.
    assert mats[e[0]][1, 0] > 0 and not any(mats[e[0]][c, 1] for c in A)
    for j, k in zip(I, d):
        assert mats[k][j, 0] == 0 and not any(mats[k][c, j] for c in A)
        if j != 1:
            t = next(x for x in I if x not in (1, j))
            for g in mats.values():
                assert (g[1, 0] - g[j, 0]
                        == 3*(g[j, 1] - g[1, j]) - 2*(g[t, 1] - g[t, j]))
    print("PASS 1017 constant branches. Pure rank 160, diagonal rank 4, positive S.")
    print("PASS 12 S-free residuals of rank 11. Relation, supports, all 3 identities.")

def extras():
    bykey = {}
    for i, k in K.items():
        bykey[k-1, SKIP] = ("M", i)
        bykey[k-1, 0] = ("N", i)
        bykey[k, 0] = ("P", i)
        bykey[k, i] = ("Q", i)
        for b in I:
            if b != i:
                bykey[k, b] = ("R", i)
    assert len(bykey) == 28
    return bykey


def check_extras(rows):
    triple = {"000" + str(j) for j in I}
    pair = {"00" + "".join(jk) for jk in combinations("1234", 2)}
    for key, (kind, i) in extras().items():
        f = flex(rows[key])
        supp = lambda c: {v for a, v in f if a == c}
        zero, own = supp(0), supp(i)
        assert f and all(supp(c) for c in A)
        assert len({sum(t for (a, v), t in f.items() if a == c) for c in A}) == 1
        assert D.intersection(f) == ({(i, U[i])} if kind in "RNQ" else set())
        assert U[0] not in zero
        if kind in "MPR":
            assert zero.intersection(U) == {U[i]}
            assert f[0, U[i]] == Q(1, {"M":41, "P":46, "R":138}[kind])
        if kind == "M":
            assert own <= pair
        if kind == "P":
            assert own <= triple
        if kind in "RN":
            assert own == {U[i]}
        if kind == "R":
            assert not zero.intersection(triple)
        if kind == "N":
            assert sum(f[0, v] for v in triple) == Q(1, 41)
        if kind == "Q":
            assert f[i, U[i]] == Q(1, 46)
            assert not zero.intersection(triple | {U[i]})


def run():
    print(platform.system(), platform.release(), platform.machine(), platform.python_version())
    doc = load("affine197.json")
    axes = load("affine197-axes.json")
    assert doc["k"] == 5 and list(map(len, doc["layers"])) == [126, 179, 197]
    first, second, last = doc["layers"]
    middle = [decode(s) for s in second]
    base = [[decode(s, 197) for s in second], [decode(s) for s in last]]
    watchers = histories(first, middle)
    print("PASS 179 states reachable, initial and middle stopping laws, no earlier loss.")
    changes, targets, touched = {}, set(), [set(), set()]
    for m, i, c, t, *vals in axes:
        assert m in (0, 1) and 0 <= i < len(base[m]) and c in BR
        if m:
            assert c in A and 0 <= t < 126 and str(c) in Y[t]
            key = (c, Y[t].replace(str(c), "", 1))
        else:
            assert 0 <= t < 197
            targets.add(t)
            key = (c, t)
        assert key in base[m][i] and (m, i, key) not in changes
        vals = tuple(map(Q, vals))
        assert len(vals) == 8 and sum(vals[:4]) == sum(vals[4:]) == 0
        changes[m, i, key] = vals
        touched[m].add(i)
    assert len(changes) == 396 and touched == [set(K.values()), set(range(177, 197))]
    assert not (targets & touched[1])
    moves = {(i, c) for m, i, (c, v) in changes if not m}
    assert moves == {(k, SKIP) for k in K.values()}
    exceptional = set(extras())
    variable = moves | exceptional
    allkeys = set(product(range(179), BR))
    route = {}
    for i, r in enumerate(base[0]):
        for b in BR:
            route[i, b] = {t: v for (j, t), v in r.items() if j == b}
    assert {k for k in allkeys if touched[1].intersection(route[k])} == exceptional
    static = {k for k in allkeys - variable if route[k]}
    assert len(static) == 1017 and sum(bool(r) for r in route.values()) == 1049
    # Stage 1. Compute all static branches once and aggregate immutable histories once.
    frozen_law = {}
    for k in allkeys - variable:
        frozen_law[k] = mix(base[1], route[k])
    atoms = [disintegrate(r) for r in base[1]]
    frozen = {k: mix(atoms, route[k]) for k in frozen_law}
    for k in frozen:
        assert frozen[k] == disintegrate(frozen_law[k])
    test_base({k: frozen[k] for k in static})
    fixed_prep = {k: prepared(r) for k, r in frozen.items()}
    moving_histories = {}
    still = Q(0)
    for k, count in watchers.items():
        w7, b, mu = k
        if any((i, j) in variable for i, _ in mu for j in (SKIP, b)):
            moving_histories[k] = count
        else:
            still += check_history(k, count, frozen_law, fixed_prep)

    # Stage 2. A table entry at (e_a,e_d) adds one coefficient from each block.
    label_union = defaultdict(set)
    branch_union = defaultdict(set)
    for a, d in product(range(4), repeat=2):
        paths, answers = [[r.copy() for r in level] for level in base]
        for (m, i, key), vals in changes.items():
            r = (paths, answers)[m][i]
            r[key] += vals[a] + vals[4+d]
            assert r[key] >= 0
            if not r[key]:
                del r[key]
        for r, stop in zip(paths, middle):
            assert masses(r) == masses(stop)
        split = atoms.copy()
        for i, r in enumerate(answers):
            masses(r)
            if i in touched[1]:
                split[i] = disintegrate(r)
            label_union[i].update(split[i])
        actual = frozen.copy()
        table = frozen_law.copy()
        prep = fixed_prep.copy()
        for k in variable:
            i, b = k
            tr = {j: t for (u, j), t in paths[i].items() if u == b}
            assert tr
            table[k] = mix(answers, tr)
            actual[k] = mix(split, tr)
            assert actual[k] == disintegrate(table[k])
            prep[k] = prepared(actual[k])
            branch_union[k].update(actual[k])
        check_extras(actual)
        aggregate = still + sum(check_history(k, count, table, prep)
                                for k, count in moving_histories.items())
        assert aggregate / (5**7) == Q(48, 15625)
    for keys in (*label_union.values(), *branch_union.values()):
        verify_support(keys)
    assert len(label_union) == 197 and len(branch_union) == 32
    print("PASS 16 vertices, 28 exceptional branches including all R choices, 4 varying skips.")
    print("PASS common minimizing input at each old word. No product of varying factors.")
    print("PASS all 1070 groups, uniform final deficit 48/15625, consistent branch masses.")
    print("Conditional minimum 160 + 4 + 1 + 12 + 20 = 197 by label-audit.ru.md.")


if __name__ == "__main__":
    run()

