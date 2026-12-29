"""Finite exact-histogram LP. All rows have the form Ax = b or Ax >= b.
Column zero is the nonnegative maximum excess. All other columns are
nonnegative output masses, indexed by partial transcript and histogram.
Only the suffix after the first K forced reads is represented.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

STAR = -1


def starts(m, k, cap=None):
    """Integer partitions of k into m possibly zero parts."""
    if cap is None:
        cap = k
    if not m:
        if k == 0:
            yield ()
        return
    for x in range(min(k, cap), (k + m - 1) // m - 1, -1):
        for rest in starts(m - 1, k - x, x):
            yield (x,) + rest


def histograms(k, upper):
    if not upper:
        if k == 0:
            yield ()
        return
    for n in range(max(0, k - sum(upper[1:])), min(upper[0], k) + 1):
        for tail in histograms(k - n, upper[1:]):
            yield (n,) + tail


def matching(word):
    return product(*[(a, STAR) for a in word])


def counts(c, transcript):
    return tuple(n + transcript.count(a) for a, n in enumerate(c))


def target(c, word):
    k = sum(c)
    n = counts(c, word)
    return {g: Q(prod(comb(x, y) for x, y in zip(n, g)), comb(k+len(word), k))
            for g in histograms(k, n)}


def model(c, depth):
    k, m = sum(c), len(c)
    alphabet = tuple(range(m))
    columns = [('t',)]
    rows = []
    out = {}
    law = {}
    for j in range(1, depth+1):
        for h in product(alphabet + (STAR,), repeat=j):
            if STAR in h:
                out[h] = {}
                for g in histograms(k, counts(c, h)):
                    out[h][g] = len(columns)
                    columns.append((h, g))
            else:
                law[h] = target(c, h)

    # Outputs on fully read suffixes are determined by residual masses.
    # Require those residuals to be nonnegative for each word and histogram.
    for word, dist in law.items():
        partial = [out[h] for h in matching(word) if STAR in h]
        for g, p in dist.items():
            row = {d[g]: -1 for d in partial if g in d}
            if row:
                rows.append(('>=', -p, row))

    # Reach is the sum of output masses. Each read child gets the same
    # read mass. The analogous identity for a fully read prefix follows
    # by subtracting these identities from the unit total output mass.
    for h, outputs in out.items():
        if len(h) < depth:
            for a in alphabet:
                row = {i: -1 for i in outputs.values()}
                row.update({i: 1 for i in out[h+(STAR,)].values()})
                row.update({i: 1 for i in out[h+(a,)].values()})
                rows.append(('=', Q(0), row))

    # The last symbol is irrelevant for cost. Sum skipped masses along
    # each possible prefix of length depth-1 and add the excess variable.
    for word in product(alphabet, repeat=depth-1):
        row = {0: 1}
        bound = Q(0)
        for j in range(depth):
            prefix = word[:j]
            choices = [law[prefix+(a,)] for a in alphabet]
            bound += sum(min(d.get(g, 0) for d in choices) for g in choices[0])
            for h in matching(prefix):
                row.update({i: 1 for i in out[h+(STAR,)].values()})
        rows.append(('>=', bound, row))
    return columns, rows
