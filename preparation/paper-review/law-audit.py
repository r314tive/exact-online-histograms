"""Independent exact checks of §§8 and 9.1 for build 08.
Run locally with nice -n 15 python3 -IBS paper-review/law-audit.py.
Only packet_read(...,0,'B') is input data from packet.py.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache, reduce
from itertools import combinations as choose, combinations_with_replacement as cwr
from math import comb
from operator import and_
from pathlib import Path
import json
import runpy

if not __debug__:
    raise SystemExit("Run without -O")
root = Path(__file__).resolve().parent
r0 = runpy.run_path(str(root / "packet.py"))["packet_read"]
I = range(5)
u = (1,) * 5


def vector(word):
    return tuple(word.count(k) for k in I)


def change(z, add=(), sub=()):
    return tuple(z[k] + add.count(k) - sub.count(k) for k in range(len(z)))


def scale(row, a):
    return Counter({k: a * v for k, v in row.items() if v})


def rest(total, *parts):
    answer = total.copy()
    for part in parts:
        assert all(w >= 0 for w in part.values())
        answer.subtract(part)
    assert min(answer.values(), default=0) >= 0
    return +answer


@cache
def law(z):
    # A key of size K is a skip answer. A key of size K-1 is a read old part.
    K = len(z)
    I = range(K)
    past = tuple(k for k in I for _ in range(z[k]))
    factor = F({5: 336, 6: 84}[K], comb(len(past) + 1, K))
    full = [scale(Counter(tuple(t.count(k) for k in I) for t in choose(past + (b,), K)), factor) for b in I]
    sk = reduce(and_, full)
    result = []
    for c, row in enumerate(full):
        residual = rest(row, sk)
        assert all(y[c] > 0 for y in residual)
        result.append(sk + Counter({change(y, sub=(c,)): w for y, w in residual.items()}))
    return result


def shared(rows, mass):
    K = len(rows)
    assert K in (5, 6)
    for row in rows:
        assert row.total() == mass
        assert all(w >= 0 and len(z) == K and min(z) >= 0 and sum(z) in (K-1, K) for z, w in row.items())
    meet = reduce(and_, rows)
    sk = Counter({z: w for z, w in meet.items() if sum(z) == K})
    assert all(sum(w for z, w in row.items() if sum(z) == K) == sk.total() for row in rows)
    return sk.total(), rest(meet, sk)


def joint(z, states):
    _, oracle = shared(law(z), {5: 336, 6: 84}[len(z)])
    for c in range(len(z)):
        assert not rest(law(z)[c], *(rows[c] for rows, _ in states))
    return rest(oracle, *(shared(rows, m)[1] for rows, m in states)).total()


def gamma(i, j, c):
    return F(0) if c == i else F(1) if c == j else F(4, 3)


def packet(i, j, v, b, last):
    out = Counter({change(u, (j,), (i,)): 6 if last else 16})
    out[change(u, sub=(i,))] = gamma(i, j, b) if last else 16 + v * gamma(i, j, b)
    for k in set(I) - {i, j}:
        theta = F((i == b) - (k == b), 3)
        out[change(u, (j,), (i, k))] = 3 + theta if last else 8 + v * theta
    return +out


def read(i, j, v, b, c):
    row = Counter()
    for (tag, old), w in r0(i, j, b, c, F(0), "B").items():
        assert sum(old) == (5 if tag == 's' else 4)
        row[old] += w
    if b != i:
        row[change(u, (b,), (i,))] += v
    else:
        for k in set(I) - {b}:
            row[change(u, sub=(k,))] += v * gamma(k, b, c) / 4
    return +row


def audit(j, v):
    J = set(I) - {j}
    z = change(u, (j,))
    Y, C = 56 + v, 112 - 4 * v
    assert 4 * Y + C == 336 and (Y - 56) + 3 * Y + C == 280
    m = {i: [packet(i, j, v, b, False) for b in I] for i in J}
    q = {i: [packet(i, j, v, c, True) for c in I] for i in J}
    r = {(i, b): [read(i, j, v, b, c) for c in I] for i in J for b in I}
    assert all(shared(m[i], Y)[0] == 16 for i in J)
    cm = [rest(law(z)[b], *(m[i][b] for i in J)) for b in I]
    cq = [Counter({u: 24}) + Counter({change(u, sub=(k,)): 6 for k in I if k != c}) for c in I]
    assert shared(cm, C)[0] == 48
    assert joint(z, [(m[i], Y) for i in J] + [(cm, C)]) == 4 * v
    for b in I:
        terminal = [(q[i], 16) for i in J] + [(r[i, b], Y-16) for i in J] + [(cq, 48)]
        zb = change(z, (b,))
        cr = [rest(law(zb)[c], *(t[c] for t, _ in terminal)) for c in I]
        assert joint(zb, terminal + [(cr, C-48)]) == 4 + F(16, 3) * (b == j)

    # Partial pasts see the same post-cut mixture on the two paths.
    alpha = F(56) / Y
    low = 336
    for i in J:
        hi = change(u, (j,), (i,))
        assert shared(law(hi), 336)[0] == 56
        for a in set(I) - {i}:
            za = change(hi, (a,))
            fixed = [scale(row, alpha) for row in m[i]]
            private = [rest(law(za)[b], fixed[b]) for b in I]
            need = 96 - 16 * alpha
            assert shared(private, 280)[0] == need
            joint(za, [(fixed, 56), (private, 280)])
            first = [scale(row, alpha) for row in q[i]]
            second = [[scale(row, alpha) for row in r[i, b]] for b in I]
            zs = [change(za, (b,)) for b in I]
            residual = [[rest(law(zs[b])[c], first[c], second[b][c]) for c in I] for b in I]
            common = reduce(and_, (row for group in residual for row in group))
            low = min(low, common.total() - need)
            assert common.total() >= need
            skip = scale(common, need / common.total())
            for b in I:
                tail = [rest(row, skip) for row in residual[b]]
                joint(zs[b], [(first, 16 * alpha), (second[b], 56 - 16 * alpha),
                              ([skip] * 5, need), (tail, 280 - need)])
    return low


# Affine functions are encoded by values at 0 and 1. For a state of
# mass (w0,w1), post-cut weights have numerators A=w0(1-x), B=w1*x.
for mass in [(56, 57), (112, 108)]:
    A, B = (mass[0], 0), (0, mass[1])
    assert tuple(a+b for a, b in zip(A, B)) == mass
    assert min(A+B) >= 0
    assert tuple(F(a, mass[0]) for a in A) == (1, 0)
    assert tuple(F(b, mass[1]) for b in B) == (0, 1)
for n in range(5):
    for c in range(2):
        m0, m1 = 56*n + 112*c, 57*n + 108*c
        assert (m0 <= 224 and m1 < 224) or (m0 >= 224 and m1 >= 228)
print("All support unions and the two post-cut mixture identities checked.")
for v in [F(0), F(1), F(1, 1000003), F(7, 13), F(1000002, 1000003)]:
    slack = min(audit(j, v) for j in I)
    print(f"x={v}  25 full and 400 partial triples  min common slack={slack}")


layers = json.loads((root.parent / 'exact/data/machine179.json').read_bytes())['layers']
index = {x: n for n, x in enumerate(cwr(I, 5))}


def six(word):
    record = layers[0][index[tuple(sorted(word[:5]))]]
    masses = Counter()
    for piece in (record["next_skip"], record["next_read"][word[-1]]):
        for k, v in piece.items():
            masses[int(k)] += 336 * F(v)
    assert masses.total() == 336 and min(masses.values()) >= 0
    return +masses


main = (0, 1, 2, 3, 4, 0)
mu = six(main)
pairs = [(44, 46), (33, 35), (26, 28), (20, 22)]
assert len(set(sum(pairs, ()))) == 8
marked = 0
for i, (a, d) in enumerate(pairs, 1):
    word = tuple(sorted((0, 0) + tuple(k for k in I if k != i)))
    other = six(word)
    assert (mu[a], mu[d]) == (41, 15) and min(other[a], other[d]) > 0
    marked += mu[a] + mu[d]
    both = (vector(main), vector(word))
    h = change(u, (0,), (i,))
    allowed = {h} | {change(h, sub=(k,)) for k in set(I)-{i}}
    for b in I:
        middle = set.intersection(*(set(law(z)[b]) for z in both))
        assert middle == allowed
        if b == i:
            hidden = set.intersection(*(set(law(change(u, (l,)))[i]) for l in I))
            assert middle.isdisjoint(hidden)
    for c in I:
        skip = set.intersection(*(set(law(change(z, (b,)))[c]) for z in both for b in I))
        assert skip <= allowed
        after_j = set.intersection(*(set(law(change(z, (0,)))[c]) for z in both))
        assert all(k == i or change(u, sub=(k,)) not in after_j for k in I)
    print("".join(map(str, word)), (a, d), "other weights", other[a], other[d])
assert marked == 224
assert (F(32, 3)+4+8)/336 == F(17, 252)
print("Five state laws checked, marked mass 224/336, lower bound 17/252.")

# Equality at K=6, mass unit 1/84, by relabelling take j=0 and missing i=1.
def six_edge():
    I, u = range(6), (1,)*6
    j, i = 0, 1
    J = set(I)-{j}
    def y(extra=(), missing=()):
        return change(u, extra, missing)
    U = {k:y((),(k,)) for k in I}
    h = {k:y((j,),(k,)) for k in J}
    def check(z, states):
        assert joint(z, states) == 0
    def const(row):
        return [row]*6
    def flex(c):
        return Counter({U[k]:1 for k in I if k!=c})
    def skip(k):
        return Counter({h[k]:1, **{y((j,),(k,d)):F(1,2) for d in J-{k}}})
    def middle(k):
        return scale(skip(k),3) + Counter({U[k]:3})
    def single(b):
        return Counter({y((b,),idx):1 for n in (1,2) for idx in choose(set(I)-{b},n)})
    def read6(k,b,c):
        if b==k:
            return flex(c)+Counter({u:2, **{h[l]:F(1,2) for l in J-{b}}})
        if b==j:
            row = Counter({h[k]:1,U[k]:2})
            for d in J-{k}:
                row[y((j,),(k,d))] += F(1,2)
                row[y((j,j),(k,d))] += F(1,2)
        else:
            row = Counter({U[k]:2,h[k]:F(1,2),y((b,),(k,)):1})
            for d in J-{k,b}:
                for extra in ((j,),(b,),(j,b)):
                    row[y(extra,(k,d))] += F(1,2)
        for d,e in choose(J-{k,b},2):
            row[y((j,b),(k,d,e))] += F(1,3)
        return row
    # At u the first skip reaches one label, independent of j.
    # A read of j reaches each marked label with 12 units.
    # At h_i the first skip reaches its i label with 12 units.
    check(u, [(law(u),84)])
    assert shared(law(u),84)[0]==24
    z = y((j,))
    first_skip = [Counter({u:9})+scale(flex(b),3) for b in I]
    assert shared(first_skip,24)[0] == 9
    assert all(shared(const(middle(k)),12)[0] == 3 for k in J)
    check(z,[(first_skip,24)]+[(const(middle(k)),12) for k in J])
    for b in I:
        double = [Counter({u:4})+flex(c) for c in I]
        states = [(double,9),(const(single(b)),15)]
        for k in J:
            states += [(const(skip(k)),3),([read6(k,b,c) for c in I],9)]
        check(y((j,b)),states)
    assert shared(law(h[i]),84)[0]==12
    check(h[i],[(law(h[i]),84)])
    for a in I:
        if a == i:
            # Complete to the same full law with the other four packets and first_skip.
            assert 4*12+24 == 72
            continue
        za = y((j,a),(i,))
        mid = [rest(row,middle(i)) for row in law(za)]
        need = shared(mid,72)[0]
        check(za,[(const(middle(i)),12),(mid,72)])
        rem = [[rest(row,skip(i),read6(i,b,c)) for c,row in enumerate(law(y((j,a,b),(i,))))] for b in I]
        common = reduce(and_,(row for group in rem for row in group))
        print("K6",i,a,"need",need,"common",common.total())
        assert common.total()>=need
        q = scale(common,F(need,common.total()))
        for b in I:
            states = [(const(skip(i)),3),([read6(i,b,c) for c in I],9),(const(q),need),([rest(row,q) for row in rem[b]],72-need)]
            check(y((j,a,b),(i,)),states)
    print("K=6, m=5/7 on A, all local deficits zero.")
six_edge()
