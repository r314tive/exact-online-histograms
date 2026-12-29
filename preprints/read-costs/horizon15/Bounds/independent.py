"""Small independent checks. Run with python3 -IBS independent.py. No Lean execution."""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product
from math import comb, lcm
from pathlib import Path
import json
import platform
import re
import sys

assert __debug__
root = Path(__file__).resolve().parents[1]
kit = root
print(platform.system(), platform.release(), platform.machine(), 'Python', sys.version.split()[0])
for f in (kit/'SHA256SUMS', kit/'Bounds/Probes.lean'):
    print(str(f.relative_to(root)), sha256(f.read_bytes()).hexdigest())
files = 0
for item in (kit/'SHA256SUMS').read_text().splitlines():
    digest, filename = item.split(None, 1)
    if filename.endswith('.lean') and filename.split('/')[0] in ('CF6753', 'proofs', 'Sparse', 'extras', 'Bounds'):
        assert sha256((kit/filename).read_bytes()).hexdigest() == digest
        files += 1
print('Lean source checksums verified against the supplied manifest:', files)

def hist(w):
    return tuple(w.count(i) for i in range(5))
def start(z):
    return ''.join(map(str, sorted(z, reverse=True)))
starts = Counter(start(hist(w)) for w in product(range(5), repeat=5))
raw_histograms = {hist(w) for w in product(range(5), repeat=5)}
hist_starts = Counter(map(start, raw_histograms))
short = {hist(w) for i in range(5) for w in product(range(5), repeat=i)}
assert len(short) == len(raw_histograms) == 126
reference = json.loads((kit/'reference/counts.json').read_text())
assert set(starts) == set(reference) - {'total'}
print('Histogram starts, ordered words, multiplicity of raw start histograms, partial, fully observed, representatives, edges')
states = len(short)
masks = {d: [hist(z) for z in combinations_with_replacement(range(5), d)] for d in range(8)}
for z in sorted(starts, reverse=True):
    stabilizer = [p for p in permutations(range(5)) if all(z[i] == z[p[i]] for i in range(5))]
    assert len(stabilizer) * hist_starts[z] == 120
    P, X, R, E, C = 0, 0, 0, 0, 0
    for t in range(10):
        h = min(t, {'50000':7,'41000':6}.get(z, 5))
        if z in ('22100','21110','11111') and t <= 5:
            h = 0
        d = t-h
        full = len(masks[h]) * 5**d
        partial = sum(len(masks[k]) for k in range(h+1)) * 6**d - full
        fixed = 0
        for p in stabilizer:
            fixed += sum(all(u[i] == u[p[i]] for i in range(5)) for u in masks[h]) * sum(i == p[i] for i in range(5))**d
        nr, rem = divmod(fixed, len(stabilizer))
        assert not rem
        X += full
        P += partial
        R += nr
        if t < 9:
            E += 5*nr
            C += 5*full
    assert (P,X,R,E,C) == tuple(reference[z][k] for k in ('P','X','representatives','edges','concreteEdges'))
    print(z, starts[z], hist_starts[z], P, X, R, E)
    states += hist_starts[z]*(P+X)
print('direct expanded state count', states, 'bits', (states-1).bit_length())
assert states == 42628815 and (states-1).bit_length() == 26
scale = lcm(*(comb(n, min(n,5)) for n in range(1,16)))
assert scale == 72072
print('common denominator (1 through 15)', scale)

src = (kit/'Bounds/Probes.lean').read_text()
probes = {}
rows = {}
for s in src.splitlines():
    if s.startswith('def q'):
        m = re.fullmatch(r'def q(\d+) : Probe := ⟨(\d+),(\d+),\(vec ([0-9 ]+)\)⟩',s)
        assert m
        ident, a, extra, y = m.groups()
        v = tuple(map(int,y.split()))
        assert 0 <= int(a) < 5 and len(v) == 5 and max(v) <= 5
        probes[int(ident)] = int(a),int(extra)+1,v
    if s.startswith('def row'):
        m = re.fullmatch(r'def row(\d+) : V × Test := \(\(vec ([0-9 ]+)\),\[(.*)\]\)',s)
        assert m
        ident, x, terms = m.groups()
        z = tuple(map(int, x.split()))
        coeff = [(int(c),int(i)) for c,i in re.findall(r'\((-?\d+),q(\d+)\)',terms)]
        assert terms == ','.join(f'({a},q{i})' for a,i in coeff) and len(z) == 5
        rows[int(ident)] = z, coeff
def pair(left, right):
    if left+1 == right:
        return f'row{left}'
    i = (left+right)//2
    return f'(if i < {i} then {pair(left,i)} else {pair(i,right)})'
assert 'def pair (i : ℕ) : V × Test := '+pair(0,756)+'\n' in src
assert 'def family : Family 756 := ⟨fun i => (pair i.val).1,fun i => (pair i.val).2⟩' in src
assert len(rows) == len(probes) == 756
assert len({x for x,t in rows.values()}) == 756
choose = [[comb(i,j) for j in range(6)] for i in range(16)]
def probe_value(z, t, p):
    a,d,y = p
    n = t+d
    assert n <= 14
    k = min(n,5)
    if sum(y) != k:
        return 0
    value = scale // choose[n][k]
    for i,c in enumerate(y):
        if c:
            value *= choose[z[i]+(d if i==a else 0)][c]
            if not value:
                return 0
    return value
past_max = max(sum(z) for z,q in rows.values())
future_max = max(d for a,d,y in probes.values())
checks = 0
off_diagonal = 0
max_coefficient = 0
for j in range(756):
    z,_ = rows[j]
    t = sum(z)
    observed = [probe_value(z,t,probes[k]) for k in range(756)]
    for i in range(j,756):
        value = sum(c*observed[k] for c,k in rows[i][1])
        assert (value == 0) == (j != i)
        checks += 1
        off_diagonal += (value == 0)
    max_coefficient = max(max_coefficient, *(abs(c) for c,k in rows[j][1]))
print('exact triangle', checks, 'entries,', off_diagonal, 'zeros,', checks-off_diagonal, 'nonzero pivots.')
print('max past', past_max, 'max continuation', future_max, 'largest absolute coefficient', max_coefficient)
assert past_max == 9 and future_max == 5 and checks == 756*757//2
print('PASS')

# Restrict the verified triangle to the rows of length <=T and their own tests.
# The subtriangle proves the ordinary lower ranks used by symmetry.py without
# appealing to the general Hankel rank formula.
for T in range(6,10):
    subset = [(z,q) for z,q in rows.values() if sum(z)<=T]
    L = max(probes[k][1] for z,q in subset for _,k in q)
    assert (len(subset),L) == (126*(T-3), T-4)
    print('Ordinary subtriangle T, least test length budget, rank:',T,L,len(subset))

# Compute the common mass for 11111 by the five literal single-letter
# extensions, checking the reduction used in the S5 calculation.
num = 0
for t in range(5,15):
    for w in combinations_with_replacement(range(5),t):
        z = hist(w)
        a,b,c,d,e = z
        explicit = min((a+1)*b*c*d*e,a*(b+1)*c*d*e,a*b*(c+1)*d*e,a*b*c*(d+1)*e,a*b*c*d*(e+1))
        i,j,k,l,m = sorted(z)
        assert explicit == a*b*c*d*e + i*j*k*l
        num += 1
print('Common numerator checked against five possible last letters for',num,'pasts by histogram.')
print('PASS supplementary checks')
