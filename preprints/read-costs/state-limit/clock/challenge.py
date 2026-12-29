"""Replay a public-clock width candidate for K=3..5 using rational arithmetic.

No imports from the construction or its verifier. A protocol specifies
unconditional stop and continuation measures for each decision. A single
skip column is shared by every letter. See CHALLENGE.md for the format.
"""
import json
import re
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import and_
from pathlib import Path


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def unique(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate JSON key")
    return result


def decode(text):
    return json.loads(text, object_pairs_hook=unique)


def measure(obj, size):
    require(type(obj) is dict, "measure is not a map")
    q = Counter()
    for key, amount in obj.items():
        require(type(key) is str and re.fullmatch(r'0|[1-9][0-9]*', key), "invalid index")
        require(int(key) < size, "index out of range")
        require(type(amount) is str and
                re.fullmatch(r'[1-9][0-9]*(?:/[1-9][0-9]*)?', amount),
                "expected a positive integer or rational string")
        q[int(key)] = Q(amount)
    return q


def old_mass(reads, histograms):
    tables = []
    for c, rd in enumerate(reads):
        table = Counter()
        for idx, weight in rd.items():
            w = list(histograms[idx])
            require(w[c] >= 1, "read answer omits current letter")
            w[c] -= 1
            table[tuple(w)] = weight
        tables.append(table)
    return reduce(and_, tables).total()


def parse(row, k, histograms, size):
    fields = {"skip", "read"} | ({"next_skip", "next_read"} if size else set())
    require(type(row) is dict and row.keys() == fields, "wrong protocol fields")

    def get(prefix, width):
        x = row[prefix+"read"]
        require(type(x) is list and len(x) == k, "wrong alphabet")
        s = measure(row[prefix+"skip"], width)
        r = [measure(t, width) for t in x]
        require(all(s.total()+v.total() == 1 for v in r), "not a probability law")
        return s, r

    s, r = get("", len(histograms))
    next_laws = None
    if size:
        a, b = get("next_", size)
        require(s.total() == a.total(), "decision depends on stopping")
        next_laws = [a + v for v in b]
    return s, r, next_laws, old_mass(r, histograms)


def mix(states, func):
    result = Counter()
    for i, weight in states.items():
        for key, x in func(i).items():
            result[key] += weight*x
    return result


def validate(doc):
    require(type(doc) is dict and doc.keys() == {"k", "layers"}, "wrong document fields")
    k, layers = doc["k"], doc["layers"]
    require(type(k) is int and 3 <= k <= 5, "expected K=3, 4 or 5")
    require(type(layers) is list and len(layers) == 3 and
            all(type(x) is list and x for x in layers), "expected three nonempty layers")
    letters = range(k)
    words = list(combinations_with_replacement(letters, k))
    index = {x: j for j, x in enumerate(words)}
    histograms = [tuple(x.count(i) for i in letters) for x in words]
    widths = list(map(len, layers))
    require(widths[0] == len(words), "initial states must be indexed by histograms")
    protocol = [[parse(row, k, histograms, width) for row in layer]
                for layer, width in zip(layers, widths[1:]+[0])]

    @lru_cache(None)
    def target(past):
        # Every choice of k positions is equally likely. The argument
        # of combinations may have repeated values, as intended.
        laws = []
        total = comb(len(past)+1, k)
        for c in letters:
            freq = Counter(index[x] for x in combinations(sorted((*past, c)), k))
            laws.append(Counter({x: Q(n, total) for x, n in freq.items()}))
        skip = reduce(and_, laws)
        read = [law-skip for law in laws]
        return skip, read, old_mass(read, histograms)

    worst = [Q(0)]*3
    terminal, cumulative = 0, Q(0)

    def visit(t, word, states, paid):
        nonlocal terminal, cumulative
        require(states.total() == 1, ("lost mass", word))
        p = protocol[t]
        s, r, best = target(tuple(sorted(word)))
        require(mix(states, lambda i: p[i][0]) == s, ("skip law", word))
        loss = best-sum(weight*p[i][3] for i, weight in states.items())
        require(loss >= 0, "preparation exceeds the local optimum")
        worst[t] = max(worst[t], loss)
        for c in letters:
            require(mix(states, lambda i: p[i][1][c]) == r[c], ("read law", word, c))
            if t < 2:
                visit(t+1, word+(c,), mix(states, lambda i: p[i][2][c]), paid+loss)
            else:
                terminal += 1
                cumulative = max(cumulative, paid+loss)

    for i, h in enumerate(words):
        visit(0, h, Counter({i: Q(1)}), 0)
    require(terminal == len(words)*k**3, "missing words")
    return tuple(widths), tuple(worst), cumulative, terminal


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Use python3 -IBS challenge.py candidate.json")
    doc = decode(Path(sys.argv[1]).read_text(encoding="utf-8"))
    widths, losses, cumulative, n = validate(doc)
    print("PASS exact response and minimum reads for", n, "terminal inputs and all stops")
    print("layers", widths, "maximum width", max(widths))
    print("maximum preparation deficits", *losses, "worst cumulative", cumulative)

