"""Rebind projected coordinates to named raw states without exporter imports.
This checker never consults a digest of a projected row or file.
"""
from collections import Counter, defaultdict
from functools import lru_cache
import gc
from stream_json import from_packed
from itertools import combinations, product
import json
from math import comb, lcm, prod
import resource
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from graph import A, S, BYTE, ZERO, CASES, HERE, SOURCE, Graph, phase, flatten, counts, add, need

ACTIONS = (S, *A)
BASE = lcm(*(comb(z, 5) for z in range(6, 16)))
from graph import PINS
import hashlib

@lru_cache(None)
def vectors(t):
    return tuple(sorted((bytes(v) for v in product(range(t+1), repeat=5) if sum(v) == t), reverse=True))


Y = vectors(5)
Y_INDEX = {y: i for i, y in enumerate(Y)}


def stream(path):
    # Decode a record at a time, carrying incomplete JSON across buffers.
    decoder = json.JSONDecoder()
    with from_packed(path) as f:
        need(f.read(1) == '[', 'JSON array')
        buf, pos, sep = '', 0, False
        while True:
            if len(buf)-pos < 2048:
                buf = buf[pos:] + f.read(2**20)
                pos = 0
            if buf[pos] == ']':
                need(not buf[pos+1:].strip() and not f.read(1), 'trailing JSON')
                break
            if sep:
                need(buf[pos] == ',', 'separator')
                pos += 1
            pair, pos = decoder.raw_decode(buf, pos)
            yield pair
            sep = True


def letter(a):
    need(type(a) is int and -1 <= a < 5, 'letter')
    return S if a == -1 else a


def vector(v):
    need(type(v) is list and len(v) == 5 and all(type(x) is int and 0 <= x < 15 for x in v), 'vector')
    return bytes(v)


def history(h):
    need(type(h) is list, 'history')
    return bytes(map(letter, h))


@lru_cache(None)
def multiplicities(w):
    # Count index subsets of the ordinary positions directly. Each
    # subword is sorted again when compressed to its histogram.
    letters = bytes(a for a in A for _ in range(w[a]))
    d = Counter(counts(x) for k in range(len(letters)+1) for x in combinations(letters, k))
    return sorted(d.items())


@lru_cache(None)
def obscured(h):
    return tuple(map(bytes, product(*((a, S) for a in h))))


def active(s):
    x, y = s
    if type(x) is int:
        for u, m in multiplicities(y):
            if u != y:
                yield (x, u), m
        return
    for g, m in (((None, 1),) if x is None else multiplicities(x)):
        for v in obscured(y):
            if (g, v) != s:
                yield (g, v), m


def words(t):
    return map(bytes, product(range(6), repeat=t))


def named_sources(gr):
    b = gr.b
    if gr.split:
        for t in range(b+1):
            for h in words(t):
                if S in h or t == b:
                    yield None, h
    else:
        for t in range(b):
            for k in range(t):
                for g in vectors(k):
                    yield t, g
    for k in range(b+1):
        for g in vectors(k):
            for t in range(int(gr.split), 10-b):
                for h in words(t):
                    if k < b or S in h:
                        yield g, h


def raw_put(d, k, v):
    if d.setdefault(k, v) != v:
        raise ValueError(('incompatible label images', k))


def plus(u, v):
    return bytes(x+y for x, y in zip(u, v))


def fits(z, n):
    return all(a <= b for a, b in zip(z, n))


def child_name(b, t, g):
    return (t, g) if t < b else (g, b'')


class Binding:
    def __init__(self, gr):
        self.gr = gr
        self.unit = gr.unit
        self.B = {}                       # keyed by the child after the cut
        self.Q = defaultdict(dict)        # transcript answers
        self.moves = defaultdict(dict)    # count and merge transfers by source,action
        self.early = defaultdict(dict)    # count answers
        self.stats = Counter()
        self.load()
        paid = {}
        self.paid = {}
        for s,(d,_,_) in self.Q.items():
            if id(d) not in paid:
                paid[id(d)] = sum(d.values())
            self.paid[s] = paid[id(d)]
        self.source = {}

    def load(self):
        gr = self.gr
        b, c = gr.b, gr.c
        path = SOURCE / (('split' if gr.split else 'block') + '-' + gr.case +
                         '-10-' + ('5' if gr.split else '1') + '-' + str(b) + '.json.gz')
        need(path.name == PINS[gr.case][0], 'case')
        scale, r = divmod(self.unit, BASE)
        need(r == 0, 'unit')
        denoms = set()
        grp = gr.group

        @lru_cache(None)
        def rel(g):
            if g is None:
                return (None,)*len(grp)
            return tuple(bytes(g[j] for j in inv) for _, inv in grp)

        @lru_cache(1024)
        def histories(h):
            return tuple(h.translate(p) for p, inv in grp)

        @lru_cache(None)
        def ys(z):
            return tuple(Y_INDEX[y] for y in rel(z))

        # For each observed transcript store one joint answer distribution per
        # orbit, with the direct and inverse output permutations at each image.
        maps = []
        for j in range(len(grp)):
            direct = bytes(ys(y)[j] for y in Y)
            maps.append((direct, bytes(direct.index(i) for i in range(len(Y)))))
        raw_count = 0
        for key, rational in stream(path):
            raw_count += 1
            s, slash, d = rational.partition('/')
            den = int(d) if slash else 1
            denoms.add(den)
            v, r = divmod(int(s)*scale, den)
            need(den > 0 and not r and 0 < v <= self.unit, 'invalid mass')
            tag = key[0]
            if tag in ('P', 'X'):
                h, z = history(key[-2]), vector(key[-1])
                if tag == 'P':
                    need(len(key) == 3 and gr.split and 1 <= len(h) <= 6 and S in h, 'P')
                    g = None
                else:
                    g = vector(key[1])
                    need(len(key) == 4 and 1+gr.split <= len(h) <= 10-b and sum(g) <= b
                         and (sum(g) < b or S in h), 'X')
                available = plus(c, plus(g or ZERO, counts(h)))
                need(z in Y_INDEX and fits(z, available) and (h[-1] == S or z[h[-1]]), 'output')
                if (g,h) not in self.Q:
                    table = {}
                    for gg,hh,(direct,inverse) in zip(rel(g), histories(h), maps):
                        self.Q.setdefault((gg,hh), (table,direct,inverse))
                for gg,hh,idx in zip(rel(g), histories(h), ys(z)):
                    table,_,inverse = self.Q[gg,hh]
                    raw_put(table, inverse[idx], v)
            elif gr.split and tag in ('b', 'R'):
                g, a = vector(key[-2]), letter(key[-1])
                need(sum(g) + (a != S) <= b, 'full target')
                if tag == 'R':
                    h = history(key[1])
                    need(len(key) == 4 and len(h) == 6 and S in h and fits(g, counts(h[:5]))
                         and a in (S, h[-1]), 'transfer')
                else:
                    need(len(key) == 3, 'b')
                for (p, _), gg in zip(grp, rel(g)):
                    if tag == 'R':
                        src = (None, h[:-1].translate(p)), p[h[-1]]
                        table = self.moves[src]
                    else:
                        table = self.B
                    raw_put(table, (gg, BYTE[p[a]]), v)
            elif not gr.split and tag == 'b':
                _, t, g = key
                g = vector(g)
                need(type(t) is int and sum(g) < t <= b, 'count destination')
                for gg in rel(g):
                    raw_put(self.B, child_name(b, t, gg), v)
            elif not gr.split and tag in ('T', 'o'):
                _, t, g, a, z = key
                g, a, z = vector(g), letter(a), vector(z)
                need(type(t) is int and sum(g) <= t < b and
                     (sum(g) < t or (a == S and tag == 'T')), 'count source')
                observed = add(g, a)
                if tag == 'T':
                    need(fits(z, observed) and sum(observed)-sum(z) <= 1, 'count transfer')
                else:
                    need(z in Y_INDEX and fits(z, plus(c, observed)) and (a == S or z[a]), 'count output')
                for (p, _), gg, zz in zip(grp, rel(g), rel(z)):
                    src = (t, gg), p[a]
                    if tag == 'T':
                        raw_put(self.moves[src], child_name(b, t+1, zz), v)
                    else:
                        raw_put(self.early[src], Y_INDEX[zz], v)
            else:
                raise ValueError(tag)
        need(lcm(*denoms) == scale and raw_count == PINS[gr.case][1], 'raw record count or unit')
        self.stats['raw'] = raw_count
        rel.cache_clear()
        histories.cache_clear()
        ys.cache_clear()

