"""Check the signed history functional and its action on the price-14 family.

The first check only reads the six-letter experiment. The part following
it inspects the specific upper bound. Branch support facts and the lower
bound under stationary h_i are mathematical inputs, not recalculated here.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement as cwr
from pathlib import Path
import json
import os
import sys
variant = sys.argv[1] if len(sys.argv)>1 else 'smooth14'

if not __debug__:
    raise SystemExit('use python3 -IBS support.py')
here = Path(__file__).resolve().parent
raw = (here.parents[1] / 'exact/data/machine179.json').read_bytes()
assert sha256(raw).hexdigest() == '954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
machine = json.loads(raw)
A = '01234'
Y = [''.join(v) for v in cwr(A, 5)]
K = (44, 33, 26, 20)


def mu(w):
    # Return 672 times the six-letter state law.
    r = machine['layers'][0][Y.index(''.join(sorted(w[:5])))]
    out = Counter()
    for part in (r['next_skip'], r['next_read'][int(w[5])]):
        for key, t in part.items():
            n = 672*Q(t)
            assert n.denominator == 1 and n > 0
            out[int(key)] += int(n)
    assert sum(out.values()) == 672
    return out


positive = ('002234', '001134', '001124', '001123', '012341')
negative = '012340'
columns = [j for k in K for j in (k, k+1, k+2)] + [75]
print('columns', columns)
weights = Counter()
for w in (*positive, negative):
    row = mu(w)
    print(w, [row[k] for k in columns])
    for s, t in row.items():
        weights[s] += (-1 if w == negative else 1)*t
assert len(mu(negative)) == 9
assert sum(weights.values()) == 4*672
assert all(weights[s] >= 0 for s in range(179))
assert all((weights[k], weights[k+1], weights[k+2]) == (0, 92, 30) for k in K)
assert weights[75] == 0
print('PASS nonnegative vector, positive on', sum(weights[s] > 0 for s in range(179)),
      'states, zero on every K_i, 92 on every K_i+1')

# Adding the 561 rows avoiding all K_i gives full support on the complement
# without changing K_i+1. The six-row argument suffices for the bound.
full = weights.copy()
count = 0
for y in Y:
    for c in A:
        vector = mu(y+c)
        if all(vector[k] == 0 for k in K):
            assert all(vector[k+1] == 0 for k in K)
            full.update(vector)
            count += 1
assert count == 561 and {s for s in range(179) if full[s] == 0} == set(K)
assert min(full[s] for s in range(179) if s not in K) > 0
print('PASS optional extension with', count, 'more rows, positive on all 175 other states')

doc = json.loads((here / f'{variant}-187.json').read_bytes())
directions = json.loads((here / f'{variant}-axes.json').read_bytes())
support = {j for tag, j, c, k, *d in directions if any(map(Q, d[:4]))}
mid = doc['layers'][1]
for v in [weights, full]:
    u = Counter()
    for s, t in v.items():
        for part in [mid[s]['next_skip'], mid[s]['next_read'][0]]:
            for j, p in part.items():
                if int(j) in support:
                    u[int(j)] += t*Q(p)
    assert +u == Counter({168: Q(92*45, 69), 186: Q(92*5, 69)})
    total = Counter()
    for tag, j, c, k, *d in directions:
        for i, t in enumerate(d[:4]):
            total[i, c, k] += u[j]*Q(t)
    assert not any(total.values())
print('PASS changing labels in the functional are precisely 168 and 186 with weight ratio 9:1')
