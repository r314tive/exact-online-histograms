"""Reconstruct every full history and test transcript equations directly."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
import json

from model import model
from verify import corpus, require, unpack


def check_case(c, depth, sparse):
    k, m = sum(c), len(c)
    alphabet = range(m)
    prefix = tuple(a for a,n in enumerate(c) for _ in range(n))
    columns, _ = model(c, depth)
    x = unpack(len(columns), sparse)
    require(min(x) >= 0, "negative primal variable")
    expected = x[0]
    output = defaultdict(dict)
    for (h, g), mass in zip(columns[1:], x[1:]):
        if mass:
            output[h][g] = mass

    # Extend actual stopping words one symbol at a time. Enumerate sampled
    # position sets directly, independently of the binomial LP formula.
    law = {}
    reachable = {(): [()]}
    seen = 0
    for j in range(1, depth+1):
        for word in product(alphabet, repeat=j):
            seen += 1
            targets = Counter(tuple(sample.count(a) for a in alphabet)
                              for sample in combinations(prefix + word, k))
            norm = sum(targets.values())
            law[word] = {g: Q(v, norm) for g,v in targets.items()}
            reachable[word] = [h+(v,) for h in reachable[word[:-1]] for v in (-1,word[-1])]
            residual = law[word].copy()
            for h in reachable[word]:
                if h == word:
                    continue
                for g,v in output[h].items():
                    residual[g] = residual.get(g, 0) - v
            output[word] = residual
            require(all(v >= 0 for v in residual.values()), 'negative full mass')
            total = Counter()
            for h in reachable[word]:
                total.update(output[h])
            require(total == law[word], 'output mismatch')
    reach = {h: sum(d.values()) for h,d in output.items()}
    reach[()] = 1
    for h in reach:
        if len(h) < depth:
            for a in alphabet:
                require(reach[h+(-1,)] + reach[h+(a,)] == reach[h], 'flow mismatch')
    excess = {(): 0}
    for word in law:
        old = word[:-1]
        inspect = sum(reach[h+(word[-1],)] for h in reachable[old])
        common = sum(min(law[old+(a,)].get(g, 0) for a in alphabet) for g in law[word])
        require(inspect >= 1-common, 'below benchmark')
        excess[word] = excess[old] + inspect - (1-common)
    require(max(excess.values()) == expected, 'reconstructed cost')
    return seen, len(reach)


def replay(file):
    doc = json.loads(file.read_text())
    m,k,d = doc['m'], doc['K'], doc['D']
    expected = {tuple(reversed(p)) for p in combinations_with_replacement(range(k+1),m)
                if sum(p) == k}
    words = nodes = 0
    for rec in doc['cases']:
        c = tuple(rec['c'])
        expected.remove(c)
        pw, pn = check_case(c, d-k, rec['x'])
        words += pw
        nodes += pn
    require(not expected, 'missing initial counts')
    print(m,k,d,len(doc['cases']),words,nodes,sep='\t',flush=True)


if __name__ == '__main__':
    files = corpus()
    print('m\tK\tD\tstarts\tstopping suffixes\ttranscript nodes incl. roots')
    for file in files:
        replay(file)
