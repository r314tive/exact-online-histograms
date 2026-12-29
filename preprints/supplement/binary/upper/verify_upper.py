"""Check the binary upper bound with Python's standard library. Run without -O."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from json import loads
from math import comb
from pathlib import Path
if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parent


def words(alphabet, size):
    return map(''.join, product(alphabet, repeat=size))


def matches(word):
    return map(''.join, product(*(s+'*' for s in word)))


def swap(word):
    return word.translate(str.maketrans('AB','BA'))


def verify(filename, initial, depth):
    doc = loads((ROOT/filename).read_text())
    assert doc['c'] == list(initial) and doc['d'] == depth
    a0,b0 = initial
    out = defaultdict(lambda: [Q(0)]*3)
    for h,g,v in doc['entries']:
        assert 0 < len(h) <= depth and set(h) <= set('AB*') and '*' in h
        assert g in ('AA','AB','BB') and Q(v)>0
        assert not out[h][g.count('B')]
        out[h][g.count('B')] = Q(v)
    # Complete each full transcript with the only possible residual.
    for j in range(1,depth+1):
        for w in words('AB',j):
            a = a0+w.count('A')
            b = b0+w.count('B')
            v = [Q(s,comb(a+b,2)) for s in (comb(a,2),a*b,comb(b,2))]
            for h in matches(w):
                if h != w:
                    v = [x-y for x,y in zip(v,out[h])]
            assert min(v) >= 0
            out[w] = v
    delta = {}
    for j in range(depth):
        for h in words('AB*',j):
            parent = sum(out[h]) if j else Q(1)
            read = sum(out[h+'A'])
            assert parent == sum(out[h+'*']) + read
            assert read == sum(out[h+'B'])
            if '*' not in h:
                a = a0+h.count('A')
                b = b0+h.count('B')
                baseline = (2-Q(a*b,comb(a+b,2)))/(a+b+1)
                delta[h] = baseline-sum(sum(out[g+'A']) for g in matches(h))
    print(filename, len(doc['entries']), 'entries verified')
    return delta
