"""Finite equalities for the q-TV lower bound, no solver.

The branch formulas are mathematical premises. This script checks the
linear elimination once for each i and the carrier masses in the examples.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import json
import os

if not __debug__:
    raise SystemExit('use python3 -IBS q_tv.py')

I = '1234'
K = dict(zip(I, (44,33,26,20)))
here = Path(__file__).resolve().parent


def w(*v):
    return ''.join(sorted(v))


def obs(i, c, u, y):
    """Output at N_i in alpha units. Constant q is the unit vector e_u."""
    a, d = y[-2:]
    assert y.startswith('000')
    # No skip uses i or two copies of a nonzero symbol.
    out = Counter()
    if a != d and i not in (a, d):
        out['S', a, d, u] += 1
    if c in (a,d):
        j = a if c == d else d
        assert j != i
        out['X', j, u] += 1
        if c != i:
            out['1'] += 1 - int(j == u) - int(c == j and i == u)
    return out


def symbolic(i):
    # Compute D_i before dividing by 3! permutations.
    total = Counter()
    for j,k,l in permutations(v for v in I if v != i):
        for weight,c,u,v,events in [
            (1, i, j, k, [w('0','0','0',i,j),w('0','0','0',k,l)]),
            (1, k, i, j, [w('0','0','0',j,k),w('0','0','0',k,l)]),
            (2, k, j, i, [w('0','0','0',k,k),w('0','0','0',j,l)])]:
            assert len(set(events)) == 2
            for y in events:
                for q, sign in ((u,1),(v,-1)):
                    for t,z in obs(i,c,q,y).items():
                        total[t] += sign*weight*z
    assert {t:v for t,v in total.items() if v} == {'1':18}
    assert len(total)-1 == 24
    print('PASS i',i, 'independent S,P unknowns',len(total)-1,'canceled. D =', Q(total['1'], 6))


for i in I:
    symbolic(i)
assert Q(123,112)*(56-Q(896,41)) == Q(75,2)
assert Q(3,4)/Q(75,2) == Q(1,50)
assert Q(3,4)/(Q(75,2)-2) == Q(3,142)

for name in ['smooth14','smooth18']:
    raw = (here/f'{name}-187.json').read_bytes()
    doc = json.loads(raw)
    mid = doc['layers'][1]
    incoming = [set() for _ in doc['layers'][2]]
    for s,r in enumerate(mid):
        for c,part in enumerate([r['next_skip'], *r['next_read']], -1):
            for j in part:
                incoming[int(j)].add((s,c))
    capacities = []
    for i, k in K.items():
        wts = mid[k]['next_read'][0]
        own = 167 + (int(i)-1)*5
        assert incoming[own] == {(k,0)}
        assert sum(map(Q, wts.values()))*Q(123,2) == Q(75,2)
        for tag in wts:
            j = int(tag)
            if j != own:
                # The pure h1 or the R branch is incompatible with F(T).
                assert (45,-1) in incoming[j] or (k+1, 1 + (int(i) % 4)) in incoming[j]
        capacities.append(Q(wts[str(own)])*Q(123,2))
    print(name, sha256(raw).hexdigest(), 'N capacities', *capacities,
          'necessary L_q at fixed T', Q(3,4)/min(capacities))
