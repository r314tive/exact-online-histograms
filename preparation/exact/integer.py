"""Independent per-word verification of preparation using integer suffix vectors.

No import from the forward, reverse or combinatorial verifier. Input laws and
normalization are checked by all_profiles.py separately. This calculation
tests all three preparation probabilities directly from the JSON.
"""
from pathlib import Path
from itertools import combinations_with_replacement
from hashlib import sha256
from fractions import Fraction as Q
from math import lcm,prod,factorial,comb
from collections import Counter
import json,sys,runpy

if not __debug__: raise SystemExit('Assertions required')
here=Path(__file__).resolve().parent
letters=range(5)
hists=tuple(combinations_with_replacement(letters,5))
old=tuple(combinations_with_replacement(letters,4))

def table(doc):
    assert doc['k']==5
    layers=doc['layers']
    index={x:i for i,x in enumerate(hists)}
    old_for={v:tuple(str(index[tuple(sorted(v+(i,)))]) for i in letters) for v in old}
    def convert(rec):
        # The old part must be the same before every possible last symbol.
        reads=[{k:Q(x) for k,x in row.items()} for row in rec['read']]
        common=sum((min(row.get(k,0) for row,k in zip(reads,idx,strict=True))
                    for idx in old_for.values()),Q(0))
        nex=[]
        if 'next_skip' in rec:
            sk={int(k):Q(v) for k,v in rec['next_skip'].items()}
            for row in rec['next_read']:
                law=Counter(sk)
                law.update({int(k):Q(v) for k,v in row.items()})
                assert sum(law.values())==1
                nex.append(law)
        return common,nex
    prepared=[]
    actions=[]
    den=[]
    for layer in layers:
        items=[convert(z) for z in layer]
        denominators={p.denominator for p,r in items}
        denominators.update(x.denominator for p,r in items for row in r for x in row.values())
        d=lcm(*denominators)
        def val(x):
            assert d%x.denominator==0
            return x.numerator*(d//x.denominator)
        prepared.append(tuple(val(p) for p,r in items))
        actions.append(tuple(tuple(tuple((i,val(x)) for i,x in row.items()) for row in r) for p,r in items))
        den.append(d)
    def back(t,x,v):
        return tuple(sum(n*v[i] for i,n in y[x]) for y in actions[t])
    def oracle(w):
        z=[w.count(i) for i in letters]
        f=min(prod(z[:i]+z[i+1:]) for i in letters)
        return Q(comb(len(w),4)-5*f,comb(len(w)+1,5))
    p,q,r=prepared
    for i,w in enumerate(hists): assert Q(p[i],den[0])==oracle(w)
    result={}
    for a in letters:
        v=back(0,a,q)
        for i,w in enumerate(hists): assert Q(v[i],den[0]*den[1])==oracle(w+(a,))
        for b in letters:
            v=back(0,a,back(1,b,r))
            for i,w in enumerate(hists):
                loss=oracle(w+(a,b))-Q(v[i],prod(den))
                assert loss>=0
                result[w,a,b]=loss
    assert len(result)==3150
    return result

def validate(costs,mask,edges):
    seen=Counter()
    for (w,a,b),loss in costs.items():
        t=0
        if w==tuple(letters):
            if a==b:t=2
            if (min(a,b),max(a,b)) in edges:t=1
        elif w.count(b)==2 and a not in w and len(set(w))==4:
            t=1 if (mask>>b)&1 else 2
        assert loss==Q(t,63),(w,a,b,loss,t)
        seen[t]+=5*factorial(5)//prod(factorial(w.count(j)) for j in letters)
    assert sum(seen.values())==5**8
    return tuple(costs.values())
def options():
    # Enumerate matchings by the least unclassified symbol. A free symbol is
    # either unused, made a singleton, or paired with a larger symbol.
    def gen(left):
        if not left:
            yield 0,()
            return
        i,*rest=left
        for mask,pairs in gen(rest):
            yield mask,pairs
            yield mask|1<<i,pairs
        for j in rest:
            for mask,pairs in gen([k for k in rest if k!=j]):
                yield mask|1<<i|1<<j,((i,j),)+pairs
    return gen(list(letters))
def main():
    if sys.argv[1:] not in ([],['--quick']):raise SystemExit('Use --quick or no arguments')
    spec=runpy.run_path(str(here/'all_five.py'))
    cases=sorted(set(options()))
    assert len(cases)==142
    if sys.argv[1:]:
        cases=[(0,()),(7,()),(31,()),(31,((0,1),(2,3)))]
    unique=set()
    expected={}
    for line in (here.parent/'logs/all-profiles1.log').read_text().splitlines():
        if line.startswith('PASS mask '):
            z=line.split()
            expected[int(z[2]),z[4]]=z[-1]
    assert len(expected)==142
    for ix,(mask,pairs) in enumerate(cases,1):
        p=tuple(str(i)+str(j) for i,j in pairs)
        blob=spec['encode'](mask,p)
        assert sha256(blob).hexdigest()==expected[mask,','.join(p) or '-']
        ratios=table(json.loads(blob))
        unique.add(tuple(int(v*63) for v in validate(ratios,mask,pairs)))
        if ix%20==0:print('Verified',ix,'distinct costs',len(unique))
    assert len(unique)==len(cases)
    test=set()
    if not sys.argv[1:]:
        try:validate(ratios,0,test)
        except AssertionError: pass
        else: raise AssertionError('mutant not rejected')
        print('PASS wrong order profile rejected')
    print('PASS',len(cases),'distinct full preparation tables, integer suffix computation at all stops')
if __name__=='__main__':main()
