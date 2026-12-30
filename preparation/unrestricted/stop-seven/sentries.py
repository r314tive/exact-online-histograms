"""Independent check of preparation at stops six and seven.

No final layer is consulted. Cache only by the actual response laws and
the input-independent six-letter memory mechanism. The law at stop seven
uses no irrational coefficient in these constructions.
"""
from functools import lru_cache
from itertools import combinations as choose, combinations_with_replacement as multisets
from math import comb
from fractions import Fraction as Q
from collections import Counter
import os,json
from hashlib import sha256
if not __debug__:raise SystemExit('use python3 -IBS')
alphabet=tuple(range(5))
words=tuple(multisets(alphabet,5))
index={w:i for i,w in enumerate(words)}
four={v:tuple(index[tuple(sorted(v+(a,)))]for a in alphabet) for v in multisets(alphabet,4)}
@lru_cache(maxsize=600)
def best(prefix):
    den=comb(len(prefix)+1,5)
    read=Counter(choose(prefix,4))
    # Common skip includes any full-support histogram obtained on every
    # read, as well as the base five-subsets. Compute the former explicitly.
    rows=[Counter({ids[c]:read[v]for v,ids in four.items()})for c in alphabet]
    shared=rows[0].copy()
    for row in rows[1:]:shared &= row
    optimum=sum(min(rows[c][ids[c]]-shared[ids[c]]for c in alphabet)
                for ids in four.values())
    assert 0<=optimum<=den
    return Q(optimum,den)
def amount(row):
    x=[{int(j):Q(v)for j,v in a.items()}for a in row['read']]
    return sum(min(x[c].get(ids[c],Q())for c in alphabet)for ids in four.values())
def early(doc):
    a,b,_=doc['layers']
    return verify(json.dumps([a,[{'read':r['read'],'skip':r['skip']}for r in b]],
        sort_keys=True,separators=(',',':')))
@lru_cache(maxsize=24)
def verify(serial):
    a,b=json.loads(serial)
    assert (len(a),len(b))==(126,179)
    at7=[amount(r)for r in b]
    n=0
    for v,row in zip(words,a,strict=True):
        assert amount(row)==best(v)
        for t in alphabet:
            weights=Counter()
            for item in (row['next_skip'],row['next_read'][t]):
                weights.update({int(j):Q(w)for j,w in item.items()})
            assert sum(weights.values())==1 and min(weights.values())>0
            actual=sum(w*at7[j]for j,w in weights.items())
            assert actual==best(tuple(sorted(v+(t,)))),(v,t,actual)
            n+=1
    assert n==630
    print('PASS zero early deficits 126 630',sha256(serial.encode()).hexdigest())
    return True
