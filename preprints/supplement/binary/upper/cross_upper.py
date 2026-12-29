"""Replay the conditional transcript laws by counting every pair of physical positions."""
from fractions import Fraction as Q
from itertools import product, combinations
import json
from pathlib import Path
base = Path(__file__).resolve().parent
D=8
if not __debug__:
    raise RuntimeError('Assertions required')


def all_words(k):
    return map(''.join,product('AB',repeat=k))


def invert(word):
    return ''.join('B' if x=='A' else 'A' for x in word)


def replay(start, D=D, template="opt-%d%d.json"):
    code = [start.count(c) for c in 'AB']
    cert = json.loads((base/(template%tuple(code))).read_text())
    assert cert['c']==code and cert['d']==D
    hist = {}
    for h,g,v in cert['entries']:
        assert 0<len(h)<=D and '*' in h and set(h)<=set('AB*')
        assert g in ('AA','AB','BB') and (h,g) not in hist and Q(v)>0
        hist[h,g]=Q(v)
    def mass(h):
        return sum(hist.get((h,g),0) for g in ('AA','AB','BB'))
    states={'':{'':Q(1)}}
    savings={}
    for k in range(D):
        nxt={}
        for w, law in states.items():
            items=list(combinations(start+w,2))
            baseline=Q(sum(1+(a==b) for a,b in items),len(items)*(3+k))
            skipped=sum(mass(h+'*') for h in law)
            savings[w]=baseline-(1-skipped)
            for x in 'AB':
                reach={}
                for h,weight in law.items():
                    s=mass(h+'*')
                    assert 0<=s<=weight
                    if '*' in h:
                        assert mass(h+x)==weight-s
                    reach[h+'*']=s
                    reach[h+x]=weight-s
                key=w+x
                terminal=list(combinations(start+key,2))
                for g in ('AA','AB','BB'):
                    count=sum(''.join(sorted(pair))==g for pair in terminal)
                    val=Q(count,len(terminal))-sum(hist.get((h,g),0) for h in reach if h!=key)
                    assert val>=0
                    hist[key,g]=val
                assert sum(reach.values())==1 and mass(key)==reach[key]
                nxt[key]=reach
        states=nxt
    print(start,'partial entries',len(cert['entries']),'terminal words',len(states))
    return savings
