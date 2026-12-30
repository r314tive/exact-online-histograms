"""Read-only certificate replay using the standard library and integer arithmetic.

The verifier uses the generated JSON, the given machine179, and no search or
generator code. Histograms are sorted strings. A read stores its old part.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations as choose, combinations_with_replacement as cwr, product
from math import comb, factorial, lcm, prod
from pathlib import Path
import json
import os
import platform
import sys

if not __debug__:
    raise SystemExit('use python3 -IBS verify.py')
here = Path(__file__).resolve().parent
A = '01234'
I = A[1:]
Y = [''.join(t) for t in cwr(A, 5)]
X = [''.join(t) for t in cwr(A, 4)]
corners = list(product(I, I))


def load(path):
    def unique(kv):
        assert len(dict(kv)) == len(kv)
        return dict(kv)
    raw = path.read_bytes()
    print(sha256(raw).hexdigest(), path.name)
    return json.loads(raw, object_pairs_hook=unique)


def hist(v):
    return ''.join(sorted(v))


def key(c, y):
    if c == -1:
        return '-', y
    assert A[c] in y
    return A[c], y.replace(A[c], '', 1)


def flatten(d):
    assert isinstance(d, dict)
    for k, x in d.items():
        assert str(int(k)) == k and 0 <= int(k) < 126 and Q(x) > 0
        yield Y[int(k)], Q(x)


def primal(row):
    assert len(row['read']) == 5
    return {key(c, y): v for c, m in [(-1, row['skip']), *enumerate(row['read'])]
            for y, v in flatten(m)}


def mix(mu, rows):
    out = {}
    for j, t in mu.items():
        for k, v in rows[j].items():
            out[k] = out.get(k, 0) + v*t
    return {k: v for k, v in out.items() if v}


def minprep(row):
    return sum(min(row.get((a, v), 0) for a in A) for v in X)


def label_law(row, D):
    mass = Counter()
    seen = set()
    for (a, v), x in row.items():
        assert 0 < x <= D
        mass[a] += x
        if a != '-':
            seen.add(hist(v+a))
    assert all(mass[a] + mass['-'] == D for a in A)
    # The skip law is already maximal after forgetting the read/skip bit.
    for y in seen:
        assert any(c not in y or not row.get((c, y.replace(c, '', 1)), 0) for c in A)


def early(layer, n, D):
    laws, trans = [], []
    for row in layer:
        assert set(row) == {'skip', 'read', 'next_skip', 'next_read'}
        out = {k: integer(v*D) for k, v in primal(row).items()}
        label_law(out, D)
        laws.append(out)
        assert len(row['next_read']) == 5
        maps = {}
        for c, part in zip('-'+A, [row['next_skip'], *row['next_read']]):
            targets = {}
            for j, x in part.items():
                assert str(int(j)) == j and 0 <= int(j) < n and Q(x) > 0
                targets[int(j)] = integer(Q(x) * D)
            assert sum(targets.values()) == sum(t for (a, v), t in out.items() if a == c)
            maps[c] = targets
        for c in A:
            maps[c] = dict(Counter(maps[c]) + Counter(maps['-']))
            assert sum(maps[c].values()) == D
        trans.append(maps)
    return laws, {c: [m[c] for m in trans] for c in A}


def integer(x):
    assert x.denominator == 1
    return x.numerator


@cache
def target(z):
    # All choices of old positions with their multiplicities. Only the
    # five-symbol histogram containing every letter can be skipped extra.
    old = Counter(''.join(v) for v in choose(z, 4))
    phi = min(old[A.replace(a, '')] for a in A)
    law = Counter(('-', ''.join(y)) for y in choose(z, 5))
    if phi:
        law['-', A] += phi
    for v, m in old.items():
        for c in A:
            t = m - phi*(hist(v+c) == A)
            assert t >= 0
            if t:
                law[c, v] = t
    n = comb(len(z)+1, 5)
    assert all(sum(x for (a, v), x in law.items() if a in ('-', c)) == n for c in A)
    return law, n, phi, minprep(law)


def compare(law, z, scale):
    ref, n, phi, prep = target(z)
    assert law.keys() == ref.keys() and all(v*n == scale*ref[k] for k, v in law.items()), z
    return n, phi, prep


def profile6(w, t, b, p, q):
    # Six times d, d = 336 times the deficit.
    z = hist(w+t)
    if len(set(z)) == 5:
        r = next(c for c in A if z.count(c) == 2)
        if r == '0':
            return 136 if b == '0' else 24
        return (64 if t in ('0', r) else 32) if b == r else 0
    if len(set(z)) == 4 and z.count('0') >= 2:
        i = next(c for c in I if c not in z)
        return z.count('0') * (8*(p == i) + (16 + 2*(q == i) if b == '0' else 7 if b == i else 8))
    return 0


def verify(width):
    data = load(here/f'{variant}-{width}.json')
    assert set(data) == {'k', 'layers'} and data['k'] == original['k'] == 5
    first, mid, last = data['layers']
    assert [len(r) for r in data['layers']] == [126, 179, width]
    assert first == original['layers'][0]
    assert all(set(r) == {'skip', 'read'} for r in last)
    raw = [primal(r) for r in last]
    assert len({frozenset(r.items()) for r in raw}) == width
    directions = [[{} for r in last] for _ in range(8)]
    seen = set()
    for tag, j, c, k, *d in changes:
        assert tag == 1 and 0 <= j < width and -1 <= c < 5 and 0 <= k < len(Y)
        assert (j, c, k) not in seen
        seen.add((j, c, k))
        pos = key(c, Y[k])
        d = list(map(Q, d))
        assert pos in raw[j] and len(d) == 8 and any(d) and sum(d[:4]) == sum(d[4:]) == 0
        for z, x in enumerate(d):
            if x:
                directions[z][j][pos] = x
    values = [x for layer in [raw, *directions] for row in layer for x in row.values()]
    for row in first+mid:
        for m in [row['skip'], *row['read'], row['next_skip'], *row['next_read']]:
            values.extend(map(Q, m.values()))
    D = lcm(*(x.denominator for x in values))
    print('Width', width, 'unit', D)
    for layer in [raw, *directions]:
        for row in layer:
            for k, x in row.items():
                row[k] = integer(x*D)
    f, T = early(first, 179, D)
    m, W = early(mid, width, D)
    p_moves, q_moves = set(), set()
    for z, layer in enumerate(directions):
        for j, row in enumerate(layer):
            observable = Counter()
            for (a, v), val in row.items():
                for c in (A if a == '-' else a):
                    observable[c, v if a == '-' else hist(v+c)] += val
            if any(observable.values()):
                (p_moves if z < 4 else q_moves).add(j)
    extra = {167 + 5*(int(k)-1) for k in direct}
    assert p_moves == {166 + 5*k + e for k in range(4) for e in (0, 3, 4)} | {168, 186} | extra
    assert q_moves == {166 + 5*k + e for k in range(4) for e in (1, 2)}
    assert len(p_moves) == 14+len(direct) and len(q_moves) == 8 and p_moves & q_moves == {168} | extra
    # All 16 corners share an actual minimizer, label by label and old part
    # by old part. Compute preparation before any mixture of labels.
    prep = {k: [] for k in corners}
    max_lip_p, max_lip_q, joint_bound = Q(0), Q(0), Q(0)
    for j, center in enumerate(raw):
        label_law(center, D)
        minimizers = {v: {a for a in A if center.get((a, v), 0) ==
                          min(center.get((c, v), 0) for c in A)} for v in X}
        for p, q in corners:
            row = {k: x + directions[int(p)-1][j].get(k, 0) + directions[int(q)+3][j].get(k, 0)
                   for k, x in center.items()}
            assert min(row.values()) >= 0
            label_law({k: x for k, x in row.items() if x}, D)
            prep[p, q].append(minprep(row))
            for v in X:
                m0 = min(row.get((a, v), 0) for a in A)
                minimizers[v].intersection_update(a for a in A if row.get((a, v), 0) == m0)
                assert minimizers[v]
        # Sharp Lipschitz coefficients from TV on each simplex to TV on
        # conditional output, maximized over labels and last letters.
        if j in p_moves | q_moves:
            local = [Q(0), Q(0)]
            for off in (0, 4):
                for u, v in choose(range(off, off+4), 2):
                    for c in A:
                        delta = Counter()
                        for z, sign in ((u, 1), (v, -1)):
                            for (a, t), x in directions[z][j].items():
                                if a in ('-', c):
                                    delta[t if a == '-' else hist(t+c)] += sign*x
                        dist = Q(sum(map(abs, delta.values())), 2*D)
                        local[off//4] = max(local[off//4], dist)
                        if off:
                            max_lip_q = max(max_lip_q, dist)
                        else:
                            max_lip_p = max(max_lip_p, dist)
            joint_bound = max(joint_bound, sum(local))
    assert joint_bound == max_lip_p == (Q(2, 3) if variant.startswith('smooth') else 1)
    assert max_lip_q == expected_q
    print('PASS simultaneous old-part minima', width*70, 'distinct center labels', width)
    print('p', sorted(p_moves), 'q', sorted(q_moves), 'joint', len(p_moves | q_moves))
    print('TV sensitivities p', max_lip_p, 'q', max_lip_q, 'joint', joint_bound)
    mprep = [minprep(v) for v in m]
    reached = [set(), set()]
    counts = Counter()
    total, peak = Counter(), Counter()
    for i, w in enumerate(Y):
        weight = factorial(5)//prod(factorial(w.count(c)) for c in A)
        n, phi, p0 = compare(f[i], w, D)
        assert minprep(f[i])*n == p0*D
        counts[6] += weight*5
        for t in A:
            mu = T[t][i]
            reached[0].update(mu)
            n, phi, p0 = compare(mix(mu, m), hist(w+t), D**2)
            assert sum(x*mprep[j] for j, x in mu.items())*n == p0*D**2
            counts[7] += weight*5
            for b in A:
                nu = mix(mu, W[b])
                reached[1].update(nu)
                assert sum(nu.values()) == D**2
                n, phi, p0 = compare(mix(nu, raw), hist(w+t+b), D**3)
                assert n == 56 and p0 == 35-5*phi
                for direction in directions:
                    assert not mix(nu, direction)
                for k, credits in prep.items():
                    loss = 6*p0*D**3 - 336*sum(x*credits[j] for j, x in nu.items())
                    assert 6*loss == profile6(w, t, b, *k)*D**3, (w, t, b, k)
                    total[k] += loss * weight
                    peak[k] = max(peak[k], loss)
                counts[8] += weight*5
    assert reached == [set(range(179)), set(range(width))]
    assert counts == {j: 5**j for j in (6, 7, 8)}
    assert {Q(x, 336*D**3*5**7) for x in total.values()} == {Q(48, 15625)}
    assert {Q(x, 336*D**3) for x in peak.values()} == {Q(17, 252)}
    print('PASS reachable 126 179', width, 'all stop laws', sorted(counts.items()))
    print('PASS no earlier deficit, 3150 histories x 16 profiles, mean 48/15625, peak 17/252')


if __name__ == '__main__':
    print(platform.platform(), platform.machine(), sys.version, 'nice', (os.nice(0) if hasattr(os,'nice') else 'n/a'))
    original = load(here.parents[1]/'exact/data/machine179.json')
    choices = {'slice14': ('', Q(18, 61)), 'balanced': ('', Q(3, 122)),
               'qsharp': ('1234', Q(1, 50)), 'smooth14': ('', Q(3, 118)),
               'smooth15': ('1', Q(3, 130)), 'smooth16': ('13', Q(3, 130)),
               'smooth17': ('134', Q(1, 46)), 'smooth18': ('1234', Q(1, 50))}
    for variant in (sys.argv[1:] or ['smooth14','smooth18']):
        direct, expected_q = choices[variant]
        changes = load(here/f'{variant}-axes.json')
        for width in ((187, 188, 189) if not direct else (187,)):
            verify(width)
