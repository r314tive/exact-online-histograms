"""Intersections on all 926 pure branches cannot be used unconditionally.
Construct a legal shared skip-only label in memory. All branch laws unchanged.
"""
from pathlib import Path
from itertools import combinations_with_replacement as multicomb, permutations
from hashlib import sha256
from fractions import Fraction as Q
import json
base=Path(__file__).resolve().parents[1]
src=(base/'critique30/affine191.json').read_bytes()
print('affine191.json',sha256(src).hexdigest())
_,mid,last=json.loads(src)['layers']
Y=list(multicomb(range(5),5))
def pure_skip(k):
    z=last[int(k)]
    if not any(z['read']) and len(z['skip'])==1 and Q(next(iter(z['skip'].values())))==1:
        return Y[int(next(iter(z['skip'])))]
def transition(i,t):
    a=mid[i]
    return {int(k):Q(v) for k,v in (a['next_skip'] if t<0 else a['next_read'][t]).items()}
def Yij(i,j):return tuple(sorted([i]+[t for t in range(5) if t!=j]))
def delta(y):
    out={}
    for i in range(len(y)):
        v=y[:i]+y[i+1:]
        if len(set(v))==3:out[v]=out.get(v,0)-1
    return out
assert pure_skip(40)==Yij(1,4) and pure_skip(46)==Yij(2,4)
for b,target in [((59,3),Q(3,28)),((134,2),Q(1,28))]:
    t=transition(*b)
    assert t[40]==t[46]==target
    old=t.copy()
    t[40]-=target; t[46]-=target; t[191]=2*target
    assert min(t.values())>=0 and sum(t.values())==sum(old.values())
    for y in Y:
        oldskip=sum(p*Q(last[k]['skip'].get(str(Y.index(y)),0)) for k,p in old.items())
        newskip=sum(p*Q(last[k]['skip'].get(str(Y.index(y)),0)) for k,p in t.items() if k!=191)+t[191]*Q(y in {pure_skip(40),pure_skip(46)},2)
        assert oldskip==newskip
    for k in set(t)-{40,46,191}:assert t[k]==old[k]
    print(b,'replace weights on labels 40,46',target,'each, by one weight',2*target,'on their equiprobable mixture')
print('Twice the two-block defect',delta(pure_skip(40))|delta(pure_skip(46)))
instances=set()
for i,j,t,l in permutations(range(1,5)):
    p=(132+2*i,t)
    for h in range(179):
        for c in range(-1,5):
            if (h,c)==p:continue
            common=transition(*p).keys()&transition(h,c).keys()
            if {Yij(i,j),Yij(t,j)}<={pure_skip(k) for k in common}:
                instances.add(((h,c),(i,j,t,l)))
print('All contacts with this pair among other branches',len(instances))
print('PASS exact skip-only refactorization. No read weights or conditional read laws change.')
