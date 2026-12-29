"""Recover named D15 true states and verify graph links without a digest check."""
from collections import Counter
from itertools import permutations
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PROJECTED = HERE.parent / 'export'
SOURCE = Path()  # Logical JSON names only. stream_json resolves each start to a V3 file.
CASES = ('50000', '41000', '32000', '31100', '22100', '21110', '11111')
A = tuple(range(5))
S = 5
BYTE = tuple(bytes([a]) for a in range(6))
ZERO = bytes(5)


def need(test, *msg):
    if not test:
        raise ValueError(msg)


def counts(h):
    return bytes(h.count(i) for i in A)


def add(g, a):
    return g if a == S else g[:a] + BYTE1[g[a]+1] + g[a+1:]


BYTE1 = tuple(bytes([a]) for a in range(15))


def flatten(s):
    left, right = s
    if isinstance(left, int):
        return right
    if left is None:
        return counts(right)
    return bytes(x + y for x, y in zip(left, counts(right)))


def phase(s):
    return 'C' if isinstance(s[0], int) else 'P' if s[0] is None else 'T'


def physical(s):
    x, y = s
    if x is None:
        return (0, len(y), y)
    if type(x) is int:
        return (0, x, tuple(-a for a in y))
    return (1, tuple(-a for a in x), len(y), y)


def digits(vals):
    return ''.join(str(v) for v in vals) or '-'


def name(s):
    x, y = s
    return (phase(s), digits(y if type(x) is int else x or ()), digits(y if type(x) is not int else ()))


def orbit(c):
    return [(bytes.maketrans(bytes(A), bytes(p)), tuple(p.index(a) for a in A))
            for p in permutations(A) if bytes(c[j] for j in p) == c]


class Graph:
    def __init__(self, case):
        self.case = case
        self.c = bytes(map(int, case))
        self.split = case in ('22100', '21110', '11111')
        self.b = 7 if case == '50000' else 6 if case == '41000' else 5
        self.group = orbit(self.c)
        self.root = (None, b'') if self.split else (0, ZERO)
        self.unit = PINS[case][3]
        self.concrete = {}
        self.representatives = {}
        self.steps = 0
        self.paths = 0
        self._images = {}
        frontier = {self.root: 1}
        for t in range(10):
            need(sum(frontier.values()) == 5**t, 'wrong number of prefixes', t)
            if self.split and t <= self.b:
                expected = 5**t
            else:
                expected = comb(min(t, self.b)+4, 4)*5**max(0, t-self.b)
            need(len(frontier) == expected, 'wrong concrete support', t)
            following = Counter()
            for s, weight in frontier.items():
                need(s not in self.concrete and sum(flatten(s)) == t, 'depth', s)
                canon, p = self.canon(s)
                self.concrete[s] = (canon, p)
                self.representatives[canon] = t
                if t < 9:
                    for a in A:
                        following[self.next(s, a)] += weight
                self.paths += 5*weight
            frontier = following
        need(self.paths == sum(5**t for t in range(1, 11)), 'stopped paths')
        self.order = sorted(self.representatives, key=physical)
        self.ids = {s: i for i, s in enumerate(self.order, 1)}
        self.links = {}
        incoming = Counter()
        for s in self.order:
            need(self.concrete[s][0] == s, 'representative not fixed', s)
            if self.representatives[s] == 9:
                self.links[self.ids[s]] = (0,)*5
            else:
                dst = tuple(self.ids[self.concrete[self.next(s, a)][0]] for a in A)
                self.links[self.ids[s]] = dst
                incoming.update(dst)
        need(set(incoming) == set(range(2, len(self.order)+1)), 'unreachable representative')
        # All concrete nonterminal edges, including each recanonicalization.
        # The physical incoming letter must be relabeled with the source.
        for s, (rep, p) in self.concrete.items():
            if self.representatives[rep] == 9:
                continue
            for a in A:
                nxt = self.next(s, a)
                child = self.concrete[nxt][0]
                need(self.links[self.ids[rep]][p[a]] == self.ids[child], 'inconsistent lift', s, a)
                need(flatten(nxt) == add(flatten(s), a), 'wrong child label', s, a)
                self.steps += 1
        self._images.clear()

    def next(self, s, a):
        x, y = s
        if type(x) is int:
            w = add(y, a)
            return (x+1, w) if x+1 < self.b else (w, b'')
        if x is None and len(y) == self.b:
            return counts(y), BYTE[a]
        return x, y + BYTE[a]

    def canon(self, s):
        x, y = s
        z = y if type(x) is int else x
        if z is None:
            return min((((None, y.translate(p)), p) for p, _ in self.group))
        if z not in self._images:
            vals = [(bytes(z[i] for i in inv), p) for p, inv in self.group]
            smallest = min(v for v, _ in vals)
            self._images[z] = smallest, [p for v, p in vals if v == smallest]
        m, perms = self._images[z]
        if type(x) is int:
            return (x, m), perms[0]
        return min((((m, y.translate(p)), p) for p in perms))


PINS = {'22100': ('split-22100-10-5-5.json.gz', 16911899, 'ea8a70fdb1224af564e1a3c139a2042d5329fc7e871c1fe49cc0729bd682d643', 179338199040000000000000000), '21110': ('split-21110-10-5-5.json.gz', 12906133, '7155f20135c714227a89e33faed8ff4b00fd2f7225a08563cc4bd950c12fc359', 1452639412224000000000000000), '11111': ('split-11111-10-5-5.json.gz', 819684, '6dc2d9932a5a0752509d3559045f039caf028d06ada52e7f38f2f1f0be9130f3', 37362124800000000000000), '50000': ('block-50000-10-1-7.json.gz', 145473, '4789f7fe09d0d4199f74d9c96b2c72bcc970dccf45f919c358051ea078bb43c6', 224172748800000000000000), '41000': ('block-41000-10-1-6.json.gz', 2457549, 'ee9b69f3a4e44cef60de7ae5835357a8b743a98bbf2a32d64dae3e59194de714', 20336951771136000000000000000), '32000': ('block-32000-10-1-5.json.gz', 9424593, '08aae894437af0c5f9a34fcaa3a13c0b92b936d67a8271433efd7a3ea271a79f', 50203218086461440000000000000000), '31100': ('block-31100-10-1-5.json.gz', 15505271, 'a84d576dd33b6f1947b57bd37affae6ecfe39a6e56a49512db943ce5cb29e0ba', 69726691786752000000000000000)}
