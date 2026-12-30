"""Exact local certificates for the four-packet inequalities at K=5.

No imports from the previous constructions. Mass units 1/336 throughout.
Run with nice -n 15 python3 -IBS packet.py (Python 3.10+).
Only the initial histograms affected by these policies are checked.
Others can follow Paper B without sharing any states.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache, reduce
from itertools import combinations
from math import comb
from operator import and_

I = range(5)
u = (1,) * 5


def inc(z, i, d=1):
    return z[:i] + (z[i]+d,) + z[i+1:]


def h(i, j):
    return inc(inc(u, i, -1), j)


def U(i):
    return ('r', inc(u, i, -1))


def E(i, k, j):
    return ('r', inc(h(i, j), k, -1))


def S(y):
    return ('s', y)


def Q0(c):
    return Counter({S(u): 24, **{U(i): 6 for i in I if i != c}})


def gamma(i, j, c):
    return 0 if c == i else 1 if c == j else F(4, 3)


def theta(i, k, c):
    return F((i == c) - (k == c), 3)


def plus(*rows):
    out = Counter()
    for r in rows:
        out.update(r)
    return +out


def minus(row, *others):
    out = row.copy()
    for v in others:
        out.subtract(v)
    assert min(out.values()) >= 0, -out
    return +out


def times(row, x):
    return Counter({k: w*x for k, w in row.items()})


def skips(row):
    return Counter({k: w for k, w in row.items() if k[0] == 's'})


@cache
def law(z, c):
    """Count position subsets using the past only, then apply the forced adjustment."""
    unit = F(336, comb(sum(z)+1, 5))
    occ = tuple(i for i, n in enumerate(z) for _ in range(n))
    out = Counter()
    for tag, size in (('s', 5), ('r', 4)):
        for chosen in combinations(occ, size):
            out[tag, tuple(chosen.count(i) for i in I)] += unit
    extra = min(out[U(i)] for i in I)
    out[S(u)] += extra
    out[U(c)] -= extra
    assert min(out.values()) >= 0 and out.total() == 336
    return +out


def state(rows, weight, skip_mass=None):
    """Check all stopping rows of a reached state and return its prepared coordinates."""
    assert len(rows) == 5
    sk = skips(rows[0])
    assert skip_mass is None or sk.total() == skip_mass
    for r in rows:
        assert r.total() == weight and min(r.values()) >= 0
        assert skips(r) == sk
        assert all(min(v) >= 0 and sum(v) == (5 if t == 's' else 4) for t, v in r)
    return reduce(and_, rows) - sk


def audit(z, states):
    """Verify exact joint laws, then compute actual preparation deficits by coordinate."""
    expected = [law(z, c) for c in I]
    oracle = state(expected, 336)
    for c in I:
        assert plus(*(rows[c] for rows, _, _ in states)) == expected[c]
    prepared = plus(*(state(*args) for args in states))
    return minus(oracle, prepared)


def middle(i, j, b, t):
    row = Counter({S(h(i, j)): 16-t, U(i): 16 + t*gamma(i, j, b)})
    for k in I:
        if k not in (i, j):
            row[E(i, k, j)] = 8 + t*theta(i, k, b)
    return +row


def packet_skip(i, j, c, t):
    row = Counter({S(h(i, j)): 6, U(i): (1-t)*gamma(i, j, c)})
    for k in I:
        if k not in (i, j):
            row[E(i, k, j)] = 3 + (1-t)*theta(i, k, c)
    return +row


def single(b, c):
    return plus(*(packet_skip(i, b, c, F(0)) for i in I if i != b))


def packet_read(i, j, b, c, t, mode):
    row = Counter()
    if b == j:
        row[S(h(i, j))] = 6+t
        row[U(i)] = 12 - (2*gamma(i, j, c) if mode == 'A' else 2)
        for k in I:
            if k not in (i, j):
                row[S(inc(inc(h(i, j), k, -1), j))] = 3
                row[E(i, k, j)] = 3 - (2*theta(i, k, c) if mode == 'A' else 0)
                row['r', inc(inc((0,)*5, j, 3), k)] = 2
    elif b == i:
        others = [k for k in I if k not in (j, b)]
        row[S(u)] = 12
        for k in others:
            row[S(h(k, j))] = 2+t/3
            row[U(k)] = 0 if c == k else F(11, 3) if c in (j, b) else F(10, 3)
        for k, l in combinations(others, 2):
            row[E(k, l, j)] = 2
        for k in (b, j):
            row[U(k)] = 0 if c == k else 5 if c in (b, j) else F(14, 3)
    else:
        row[U(i)] = 12
        row[S(h(i, b))] = 6+4*t/3
        row[S(h(i, j))] = 4-t/3
        for k in I:
            if k not in (b, j, i):
                row[S(inc(inc(h(i, j), k, -1), b))] = 3
                row[E(i, k, b)] = 3
                row[E(i, k, j)] = 2
        row['r', inc(inc((0,)*5, j, 2), b, 2)] = 2
    return +row


def extra_skip(j, c, t):
    row = Q0(c)
    for i in I:
        if i != j:
            row[U(i)] += t*gamma(i, j, c)
    return +row


def extra_read(j, b, c, t, mode):
    row = single(b, c)
    if mode == 'A':
        return row
    if b == j:
        for i in I:
            if i != j:
                row[S(h(i, j))] -= t
                row[U(i)] = 2 - gamma(i, j, c)
    else:
        for i in I:
            if i not in (j, b):
                row[S(h(i, b))] -= 4*t/3
    return +row


def check(t, mode):
    assert isinstance(t, F) and 0 <= t <= 1
    assert mode == 'B' or (mode == 'A' and t == 0)
    full_count, missing_count = 0, 0
    m_signature = None
    minima = {}
    missing_losses = set()
    for j in I:
        group = [i for i in I if i != j]
        es = {E(i, k, j) for i, k in combinations(group, 2)}
        z = inc(u, j)
        mid = {i: [middle(i, j, b, t) for b in I] for i in group}
        q = {i: [packet_skip(i, j, c, t) for c in I] for i in group}
        r = {(i, b): [packet_read(i, j, b, c, t, mode) for c in I]
             for i in group for b in I}
        cs = [extra_skip(j, c, t) for c in I]
        cr = [[extra_read(j, b, c, t, mode) for c in I] for b in I]
        cm = [minus(law(z, b), *(mid[i][b] for i in group)) for b in I]
        if mode == 'A':
            if m_signature is None:
                m_signature = (cm, cs, cr)
            assert m_signature == (cm, cs, cr)  # first skip from u hides j

        mstates = [(mid[i], 56, 16-t) for i in group] + [(cm, 112, 48+4*t)]
        gap7 = audit(z, mstates)
        assert gap7.total() == 4*t and set(gap7) <= es
        for b in I:
            terminal = [(q[i], 16-t, None) for i in group]
            terminal += [(r[i, b], 40+t, None) for i in group]
            terminal += [(cs, 48+4*t, None), (cr[b], 64-4*t, None)]
            gap = audit(inc(z, b), terminal)
            expected_u = (F(32 if mode == 'A' else 16, 3) if b == j else 0)
            expected_e = 4*(1-t) + (8 if mode == 'A' and b == j else 0)
            assert sum(gap[U(i)] for i in I) == expected_u
            assert sum(gap[e] for e in es) == expected_e
            assert gap.total() == expected_u + expected_e
            full_count += 1

        # On the first read at h_i followed by a=i, the other three packets and C
        # are entered with their displayed weights. On a skip, enter packet i for all a.
        # For a!=i the first read enters a single state of weight 280 instead.
        for i in group:
            y = h(i, j)
            assert state([law(y, a) for a in I], 336, 56).total() == 280
            assert 56*3+112 == 280
            for a in I:
                if a == i:
                    continue
                z0 = inc(y, a)
                rem_mid = [minus(law(z0, b), mid[i][b]) for b in I]
                other_gap = audit(z0, [(mid[i], 56, 16-t), (rem_mid, 280, 80+t)])
                assert other_gap.total() == F(10, 3)*t
                rest = [[minus(law(inc(z0, b), c), q[i][c], r[i, b][c])
                         for c in I] for b in I]
                common = reduce(and_, [x for line in rest for x in line])
                assert common.total() == (104 if a == j else 98) + t
                minima[a == j] = common.total()
                sk = times(common, F(80+t, common.total()))
                for b in I:
                    rr = [minus(x, sk) for x in rest[b]]
                    gap = audit(inc(z0, b), [(q[i], 16-t, None), (r[i, b], 40+t, None),
                                             ([sk]*5, 80+t, None), (rr, 200-t, None)])
                    missing_losses.add(gap.total())
                    missing_count += 1
    if mode == 'A':
        # A first skip from u enters M for every a. A read enters all four packets.
        assert state([law(u, a) for a in I], 336, 112).total() == 0
        assert 56*4 == 224
    assert (full_count, missing_count) == (25, 400)
    print(f"{mode} t={t}   S={64-4*t}   d7={4*t}   d8(off)={4*(1-t)}   "
          f"d8(on)={F(68,3) if mode == 'A' else F(16,3)+4*(1-t)}   "
          f"common={minima[False]},{minima[True]}   other d8={','.join(map(str,sorted(missing_losses)))}")



def edge_read(i, k, j, b):
    """Terminal row from the shared middle state Z_ik. Its mass is one."""
    if b == i:
        return Counter({S(h(k, j)): 1})
    if b == k:
        return Counter({S(h(i, j)): 1})
    return Counter({E(i, k, b): 1})


def support_read(i, j, b, c):
    """Terminal row reached on reading b from the private packet state Y_i."""
    row = packet_read(i, j, b, c, F(0), 'A')
    if b == j:
        row[U(i)] = F(28, 3)
        for k in I:
            if k not in (i, j):
                row[E(i, k, j)] = 3
    elif b == i:
        row[S(u)] -= F(2, 3)
    else:
        row[S(h(i, j))] -= F(4, 9)
        row[S(h(i, b))] -= F(2, 9)
    for k in I:
        if k not in (i, j):
            row = minus(row, times(edge_read(i, k, j, b), F(1, 9)))
    return row


def check_support():
    seen_M = None
    stats = Counter()
    mins = set()
    for j in I:
        group = [i for i in I if i != j]
        edges = list(combinations(group, 2))
        z = inc(u, j)
        ym = {i: Counter({S(h(i, j)): 15, U(i): 16,
                          **{E(i, k, j): F(23, 3) for k in group if i != k}})
              for i in group}
        yq = {i: [packet_skip(i, j, c, F(1)) for c in I] for i in group}
        yr = {(i, b): [support_read(i, j, b, c) for c in I] for i in group for b in I}
        for mode, edge_mass in [('A', F(2, 9)), ('B', F(2, 3))]:
            # M is reached on the first skip from u. O or C are the only other
            # middle states outside the packet supports in their respective modes.
            middle_states = [([ym[i]]*5, 54, 15) for i in group]
            middle_states.extend(([Counter({E(i,k,j): edge_mass})]*5, edge_mass, 0)
                                 for i, k in edges)
            assert sum(w for _, w, _ in middle_states) == (F(652,3) if mode=='A' else 220)
            if mode == 'A':
                mm = [Counter({S(u): 48, **{U(i): 16 for i in I if i != b}}) for b in I]
                sm = [Q0(c) for c in I]
                rm = [[single(b, c) for c in I] for b in I]
                if seen_M is None:
                    seen_M = mm, sm, rm
                assert seen_M == (mm, sm, rm)
                middle_states.append((mm, 112, 48))
                assert 4*54+6*edge_mass+F(20,3) == 224
                g, gs = F(20, 3), 4
                sq = [Counter({U(i): gamma(i,j,c) for i in group}) for c in I]
            else:
                g, gs = 116, 52
                sq = [extra_skip(j, c, F(1)) for c in I]
                assert 3*54+3*edge_mass+g == 280
            gr = [minus(law(z,b), *(v[b] for v,_,_ in middle_states)) for b in I]
            middle_states.append((gr, g, gs))
            assert not audit(z, middle_states)
            for b in I:
                states = [(yq[i], 15, None) for i in group]
                states += [(yr[i,b], 39, None) for i in group]
                states += [([times(edge_read(i,k,j,b), edge_mass)]*5, edge_mass, None)
                           for i,k in edges]
                if mode == 'A':
                    states += [(sm, 48, None), (rm[b], 64, None)]
                states.append((sq, gs, None))
                rest = [minus(law(inc(z,b),c), *(v[c] for v,_,_ in states)) for c in I]
                states.append((rest, g-gs, None))
                gap = audit(inc(z,b), states)
                target = F(32 if mode == 'A' else 16, 3) if b == j else 0
                assert gap.total() == target, (mode,b,gap)
                stats[mode] += 1
        for i in group:
            inc_edges = [k for k in group if k != i]
            mandatory = [([ym[i]]*5, 54, 15)]
            mandatory += [([Counter({E(i,k,j): F(2,3)})]*5, F(2,3), 0) for k in inc_edges]
            assert sum(w for _, w, _ in mandatory) == 56
            for a in I:
                if a == i:
                    continue
                z0 = inc(h(i,j),a)
                rem_mid = [minus(law(z0,b), *(v[b] for v,_,_ in mandatory)) for b in I]
                assert not audit(z0, mandatory + [(rem_mid,280,81)])
                base = [[(yq[i], 15, None), (yr[i,b],39,None)]
                        + [([times(edge_read(i,k,j,b),F(2,3))]*5, F(2,3), None)
                           for k in inc_edges] for b in I]
                rem = [[minus(law(inc(z0,b),c), *(v[c] for v,_,_ in base[b]))
                        for c in I] for b in I]
                common = reduce(and_, [x for row in rem for x in row])
                mins.add(common.total())
                assert common.total() >= 81
                sk = times(common, F(81,common.total()))
                for b in I:
                    rr = [minus(x,sk) for x in rem[b]]
                    gap = audit(inc(z0,b),base[b]+[([sk]*5,81,None),(rr,199,None)])
                    assert not gap,(i,j,a,b,gap)
                    stats['other'] += 1
    print("sharp supports",stats,"common",sorted(mins))

def corner(x,y):
    # A with x,y in {0,1}. The first-skip packets at h_i use an extra
    # state not reached from u. Complements need only be feasible.
    i, j = 1, 0
    group = [k for k in I if k != j]
    weight = 56-x-2*y/3
    extra = 56-weight
    qm = {k: Counter({S(h(k,j)): 16-x, U(k): 16,
                      **{E(k,l,j): 8-2*y/9 for l in group if l != k}}) for k in group}
    q = {k: [packet_skip(k,j,c,x) for c in I] for k in group}
    def rr(k,b,c):
        if not y:
            return packet_read(k,j,b,c,F(0),'A')
        out = support_read(k,j,b,c)
        for l in group:
            if l != k:
                out.update(times(edge_read(k,l,j,b),F(1,9)))
        return out
    z = inc(u,j)
    mm = [Counter({S(u): 48, **{U(k): 16 for k in I if k != b}}) for b in I]
    states = [(mm,112,48)] + [([qm[k]]*5, weight,16-x) for k in group]
    if extra:
        rem = [minus(law(z,b),*(v[b] for v,_,_ in states)) for b in I]
        states.append((rem,4*extra,4*x))
    assert not audit(z,states)
    for b in I:
        states = [([Q0(c) for c in I],48,None),([single(b,c) for c in I],64,None)]
        states += [(q[k],16-x,None) for k in group]
        states += [([rr(k,b,c) for c in I],40-2*y/3,None) for k in group]
        if x:
            states.append(([Counter({U(k): gamma(k,j,c) for k in group}) for c in I],4,None))
        if y:
            rest = [minus(law(inc(z,b),c),*(v[c] for v,_,_ in states)) for c in I]
            states.append((rest,F(8,3),None))
        gap = audit(inc(z,b),states)
        assert gap.total() == 4*(1-x) + ((F(32,3)+8*(1-y)) if b == j else 0)
    # By relabelling it suffices to check this one i, j.
    mid = [([qm[i]]*5,weight,16-x)]
    if extra:
        mid.append(([Counter({E(i,k,j): extra/3 for k in group if k != i})]*5,extra,0))
    mins = set()
    for a in I:
        z = inc(h(i,j),a)
        need = 80+x+16*(a==i)
        other = [minus(law(z,b),*(v[b] for v,_,_ in mid)) for b in I]
        assert not audit(z,mid+[(other,280,need)])
        base = [[(q[i],16-x,None),([rr(i,b,c) for c in I],40-2*y/3,None)] for b in I]
        if extra:
            for b in I:
                base[b].append(([times(plus(*(edge_read(i,k,j,b) for k in group if k!=i)),extra/3)]*5,extra,None))
        rest = [[minus(law(inc(z,b),c),*(v[c] for v,_,_ in base[b])) for c in I] for b in I]
        common = [reduce(and_,[row[c] for row in rest]) for c in I]
        mins.add(min(row.total() for row in common))
        sk = skips(common[0])
        assert all(skips(row)==sk and row.total()>=need for row in common)
        assert sk.total() < need
        chosen = [plus(sk,times(row-sk,F(need-sk.total(),row.total()-sk.total()))) for row in common]
        for b in I:
            rem = [minus(rest[b][c],chosen[c]) for c in I]
            audit(inc(z,b),base[b]+[(chosen,need,None),(rem,280-need,None)])
    print(f"A support corner x={x} y={y}   d8(off)={4*(1-x)}   d8(on)={F(32,3)+4*(1-x)+8*(1-y)}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for t in (F(0), F(1, 2), F(1)):
        check(t, 'B')
    check(F(0), 'A')
    check_support()
    for x in (F(0), F(1)):
        for y in (F(0), F(1)):
            corner(x, y)

