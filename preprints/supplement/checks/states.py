"""Match the finite widths to the actual table. Check the worked three-letter past."""
from pathlib import Path
from math import comb
from fractions import Fraction as Q
from itertools import combinations
from functools import reduce
from operator import and_
from collections import Counter
import re
if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parents[1]
src = (root/"paper"/"02-state-cost.tex").read_text(encoding="utf-8")
tab = src.split(r'\label{upper}',1)[1].split(r'\bottomrule',1)[0]
rows = [tuple(map(int, x)) for x in re.findall(r'(?m)^(\d+) & (\d+) & (\d+)',tab)]
assert len(rows) == 3
for k, first, last in rows:
    n = comb(2*k-1,k)
    assert first == n-1+(k+1)*(1+k*(k-1))+(k*comb(k-1,2) if k>=4 else 0)
    assert last == n+comb(2*k-2,k-1)+(7-k)*k
    assert n+comb(k,2) <= first
    assert Q((k-1)**2*(6-k), 3*(k-2)*comb(k+3,k)) == {3:Q(1,5),4:Q(3,35),5:Q(2,63)}[k]
assert rows == [(3,37,28),(4,111,67),(5,281,206)]
assert r'$N+2K^2+K$ & $N+2K^2-K+1$' in tab
assert Q(1,4*8*comb(8,5)) == Q(1,1792)
summary = src.split(r'\section{Reproduction and remaining questions}',1)[1]
values = [tuple(map(int,x)) for x in
          re.findall(r'(?m)^(\d+) & (\d+) & (\d+) & (\d+) & (\d+)', summary)]
assert [v[0] for v in values] == [3,4,5,6,7]
for k,n,signed,lo,hi in values:
    assert n == comb(2*k-1,k)
    assert (signed,lo) == (n+k,n+comb(k,2))
    assert hi == (rows[k-3][1] if k < 6 else n+2*k*k+k)
past = 'ABCAA'
laws = [Counter(''.join(sorted(x)) for x in combinations(past+c,3)) for c in 'ABC']
skip = reduce(and_, laws)
old = []
for c, law in zip('ABC',laws):
    assert (law-skip).total() == 9
    old.append(Counter({y.replace(c,'',1):w for y,w in (law-skip).items()}))
assert reduce(and_,old) == Counter({'AA':3,'AB':2,'AC':2})
assert Q(7,20)-Q(1,5) == Q(3,20)
print("PASS state table and ABCAA local law, read 9/20, preparation 7/20, attainable 3/20")

