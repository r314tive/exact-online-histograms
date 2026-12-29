"""An explicit machine for K>=6, with a public position.

Conventions:
* Every weight uses the same labelled input. A read child for each
  possible letter is an alternative, not a simultaneous outcome.
* 'row' represents actual stop decisions by ('s',y), ('p',w) and
  ('b',). They mean skip, a prepared old histogram, and one unit on
  each U_g other than the incoming letter. The weight of b is K-1.
* The 2nd layer stores positive mixtures of whole rows. Each label
  is normalized by its actual row mass, independently of the input.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import change, choose, counts, target

B = ('b',)


def plus(dest, row, scale=1):
    for y, m in row.items():
        dest[y] += scale*m


def lawed(row):
    assert all(isinstance(v, (int, Q)) and v >= 0 for v in row.values())
    return +row


class Machine:
    def __init__(self, k):
        assert k >= 6
        self.k, self.L = k, range(k)
        self.u = (1,)*k
        self.S = ('s', self.u)
        self.a = Q(4, k-2)
        self.r = Q(4*k, 3*(k+3))
        self.ind = 3*self.r/(k-3)
        self.theta = Q(2*(k+3), 3*k)
        assert 2-self.r >= self.a and self.theta <= 1

    def U(self, i):
        return change(self.u, i, -1)

    def H(self, i, j):
        return change(self.U(i), j)

    def mass(self, row):
        return row.total() + (self.k-2)*row[B]

    def base(self, q, t):
        """Actual stop and last-letter protocol at an ordinary reservoir."""
        out = Counter({('s', q): t+int(q == self.u)})
        if q == self.u:
            out[B] = 1
        else:
            for d, v in enumerate(q):
                if v:
                    out['p', change(q, d, -1)] += v
        assert self.mass(out) == self.k+t
        return out

    def reference(self, z):
        skip, read, prep = target(z)
        out = Counter({('s', y): v for y, v in skip.items()})
        out.update({('p', y): v for y, v in prep.items()})
        z0 = read[0]-prep
        f = Q(z0.total(), self.k-1)
        for c, rd in enumerate(read):
            assert prep <= rd
            assert rd-prep == Counter({self.U(i): f for i in self.L if i != c})
        out[B] = f
        return +out

    def terminal(self, key):
        """Expand a terminal label to the actual stop protocol."""
        t = key[0]
        if t in ('s', 'b'):
            return Counter({key: 1})
        if t == 'u':
            return Counter({('p', self.U(key[1])): 1})
        if t == 'o':
            assert key[1].count(0) >= 2
            return self.base(key[1], 3)
        _, i, j = key
        q = self.H(i, j)
        choices = [d for d in self.L if d not in (i, j)]
        if t == 'star':
            return Counter({('p', change(q, d, -1)): 1 for d in choices})
        assert t == 'pairs'
        return Counter({('p', change(self.H(d, j), e, -1)): 1
                        for d, e in combinations(choices, 2)})

    def expand(self, terms):
        out = Counter()
        for key, w in lawed(terms).items():
            plus(out, self.terminal(key), w)
        return lawed(out)

    def O(self, q):
        if q == self.u:
            return Counter({self.S: 4, B: 1})
        if q.count(0) == 1:
            i, j = q.index(0), q.index(2)
            return Counter({('s', q): 3, ('u', i): 2, ('star', i, j): 1})
        return Counter({('o', q): 1})

    def at_ones(self, v, w):
        """The two masked observations v,w determine the last mixture."""
        if v is None and w is None:
            return self.O(self.u)
        out = Counter()
        if v is None or w is None:
            j = v if w is None else w
            for d in self.L:
                if d != j:
                    out['s', self.H(d, j)] = self.theta
                    out['star', d, j] = self.theta/2
            return out
        z = change(change(self.u, v), w)
        for y, n in choose(z, self.k).items():
            if y.count(0) >= 2:
                out['o', y] = Q(n, 3)
            elif y.count(0) == 1:
                out['s', y] = n-self.theta*(int(y.index(2) == v)+int(y.index(2) == w))
        for d in self.L:
            if d not in (v, w):
                out['u', d] = 2
        if v == w:
            for d in self.L:
                if d != v:
                    out['star', d, v] = 1-self.theta
        else:
            out[self.S], out[B] = 2, 1
            for j, i in ((v, w), (w, v)):
                out['star', i, j] = 1-self.theta
                out['pairs', i, j] = Q(4, 3)-self.theta
        return out

    def first(self, h, observed):
        """Weights after step a, in units of 1/((K+1)(K+2))."""
        k = self.k
        a = observed
        read = a is not None
        dest = Counter()
        def Z(i, j, copies=1):
            dest['core', i, j] += (k+2-self.r)*copies
            dest['aux', i] += self.r*copies
        def ordinary(q, copies=1):
            assert q != self.u
            if q.count(0) >= 2:
                dest['o', q] += (k+2)*copies
            else:
                i, j = q.index(0), q.index(2)
                Z(i, j, Q(copies, 2))
                dest['opp', i, j] += (k+2)*Q(copies, 2)
        if h == self.u:
            dest['mask', a] = (k+2)*(k-1 if read else 2)
        elif not read:
            if h.count(0) == 1:
                Z(h.index(0), h.index(2))
            else:
                ordinary(h)
        else:
            old = Counter()
            for g, n in enumerate(h):
                if n:
                    old[change(change(h, g, -1), a)] += n
            def take(q, n):
                assert old[q] >= n
                old[q] -= n
            def pair(i, j, s):
                assert len({i, j, s}) == 3
                take(self.H(i, j), 1)
                take(self.H(i, s), 2)
                dest['core', i, j] += k+2-self.r
                dest['core', i, s] += 2*(k+2-self.r)
                for t in self.L:
                    if t not in (i, j, s):
                        dest['indicator', i, t] += self.ind
            if h.count(0) == 1:
                i, j = h.index(0), h.index(2)
                if a == i:
                    take(self.u, 2)
                    dest['double', j] += 2*(k+2)
                    for d in self.L:
                        if d not in (i, j):
                            take(self.H(d, j), 1)
                            Z(d, j)
                elif a == j:
                    take(h, 1)
                    dest['opp', i, j] += k+2
                else:
                    pair(i, j, a)
            elif h.count(0) == h.count(2) == 2 and not h[a]:
                i = next(d for d in self.L if not h[d] and d != a)
                j, s = [d for d in self.L if h[d] == 2]
                pair(i, j, s)
                take(self.H(i, j), 1)
                Z(i, j)
            for q, n in (+old).items():
                ordinary(q, n)
        start = self.base(h, 1)
        expected = (self.mass(start)-start['s', h] if read else start['s', h])
        assert dest.total() == expected*(k+2)
        return lawed(dest)

    def second(self, label, b):
        """One fixed stop protocol, separate continuation rows for skip/read."""
        k, u = self.k, self.u
        kind = label[0]
        sk, rd = Counter(), Counter()
        if kind in ('aux', 'indicator'):
            i = label[1]
            r = self.r if kind == 'aux' else self.ind
            stop = Counter({('p', self.U(i)): r})
            if b != i:
                plus(rd, self.O(self.H(i, b)), r)
            elif kind == 'aux':
                rd[self.S] = rd[B] = Q(4, 3)
            else:
                rd['u', i] = Q(12, k-3)
                rd['u', label[2]] = 4
        elif kind == 'mask':
            a = label[1]
            stop = Counter()
            if a is None:
                plus(stop, self.base(u, 2), 2)
            else:
                for d in self.L:
                    if d != a:
                        plus(stop, self.base(self.H(d, a), 2))
            plus(sk, self.at_ones(a, None), 6)
            plus(rd, self.at_ones(a, b), 6)
        elif kind == 'double':
            j = label[1]
            stop = Counter()
            plus(stop, self.base(u, 2), 2)
            plus(sk, self.O(u), 6)
            for d in self.L:
                if d != b:
                    plus(rd, self.O(self.H(d, b)), 2)
                    if b != j:
                        rd['u', d] -= 4 if d == j else 2
            if b != j:
                rd[self.S] += 2
                rd[B] += 2
        else:
            assert kind in ('core', 'opp', 'o')
            q = label[1] if kind == 'o' else self.H(label[1], label[2])
            stop = self.base(q, 2)
            plus(sk, self.O(q), 2)
            for d, v in enumerate(q):
                if v:
                    plus(rd, self.O(change(change(q, d, -1), b)), v)
            if kind == 'opp':
                i, g = label[1:]
                if b == i:
                    rd[self.S] -= 2
                    rd[B] -= 2
                    for d in self.L:
                        if d != g:
                            rd['u', d] += 4 if d == i else 2
            elif kind == 'core':
                i, g = label[1:]
                stop['p', self.U(i)] -= self.r
                sk['u', i] -= 4
                sk['star', i, g] += self.a
                if b != i:
                    plus(rd, self.O(self.H(i, b)), -self.r)
                    rd['u', i] += 4
                    rd['star', i, g] -= self.a
                else:
                    rd = Counter({self.S: Q(26, 3), B: Q(8, 3),
                                  ('star', i, g): 1-self.a, ('pairs', i, g): 2})
                    for d in self.L:
                        if d not in (i, g):
                            rd['s', self.H(d, g)] += 3
        stop, sk, rd = map(lawed, (stop, sk, rd))
        skip_mass = sum(v for t, v in stop.items() if t[0] == 's')
        assert self.mass(self.expand(sk)) == (k+3)*skip_mass
        assert self.mass(self.expand(rd)) == (k+3)*(self.mass(stop)-skip_mass)
        return stop, sk, rd


def validate(k, labelled=False):
    m = Machine(k)
    layer1, layer2 = set(), set()
    ref = lru_cache(1024)(m.reference)
    obs = {}
    groups = 0

    @lru_cache(None)
    def step(tag, b):
        stop, skip, read = m.second(tag, b)
        # Compare actual destination mixtures before expanding them.
        assert obs.setdefault(tag, (stop, skip)) == (stop, skip)
        layer2.update(skip)
        layer2.update(read)
        return stop, m.expand(skip+read)

    def test(h):
        nonlocal groups
        assert m.base(h, 1) == ref(h)
        for act in (None, *m.L):
            layer1.update(m.first(h, act))
        for a in m.L:
            z = change(h, a)
            occ = m.first(h, None)+m.first(h, a)
            expected = Counter()
            plus(expected, ref(z), 2)
            for b in m.L:
                bstop, cstop = Counter(), Counter()
                for tag, mass in occ.items():
                    stop, cont = step(tag, b)
                    f = Q(mass, m.mass(stop))
                    plus(bstop, stop, f)
                    plus(cstop, cont, f)
                assert bstop == expected, (h, a, b)
                final = Counter()
                plus(final, ref(change(z, b)), 6)
                assert cstop == final, (h, a, b, cstop-final, final-cstop)
                groups += 1

    if labelled:
        for word in combinations_with_replacement(m.L, k):
            test(tuple(word.count(i) for i in m.L))
    else:
        for h in counts(k):
            test(h)
    # Exercise every nontrivial ordered label even in orbit mode.
    for i, j in product(m.L, repeat=2):
        tags = ([('core', i, j), ('opp', i, j), ('indicator', i, j)]
                if i != j else [('double', i), ('aux', i), ('mask', i)])
        for tag in tags:
            for b in m.L:
                step(tag, b)
    for tag in layer1:
        for b in m.L:
            step(tag, b)
    n = comb(2*k-1, k)
    w1, w2 = n+2*k*k+k, n+2*k*k-k+1
    assert len(layer1) <= w1 and len(layer2) <= w2
    if labelled:
        assert groups == n*k*k
        assert len(layer1) == w1 and len(layer2) == w2
    print("PASS general K", k, "labelled" if labelled else "representatives",
          "terminal words", groups*k, "widths", w1, w2, flush=True)
    ref.cache_clear()
    step.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    validate(6, True)
    for k in (7, 8, 9):
        validate(k)

