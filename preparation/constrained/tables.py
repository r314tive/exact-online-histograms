"""Verify the comparison and the uniform center at every individual history."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
from math import prod,factorial
import runpy,json
if not __debug__:raise SystemExit('Enable assertions')
here=Path(__file__).resolve().parent
ver=runpy.run_path(str(here/'verify.py'))
table=ver['integer']['table']
base=ver['base']
def center(w,b):
    if len(set(w))==5:
        j=next(a for a in range(5) if w.count(a)==2)
        if j==0:return Q(68,3) if not b else 4
        if b!=j:return Q(0)
        return Q(32 if len(set(w[:5]))==5 or w[-1]==0 else 16,3)
    if len(set(w))==4 and w.count(0)>=2:
        t=Q(37,4) if not b else (Q(9,2) if b not in w else Q(5))
        return Q(w.count(0),3)*t
    return Q()
def main():
    raw=(here.parent/'exact'/'data'/'machine179.json').read_bytes()
    assert sha256(raw).hexdigest()=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
    orig=base['law']['load'](raw)
    old=table(orig)
    def weight(h):
        return 5*factorial(5)//prod(factorial(h.count(i)) for i in range(5))
    def mean(v):
        return sum(weight(h)*x for (h,a,b),x in v.items())/5**8
    assert mean(old)==Q(54,15625)
    for name,n,m,u in [
        ('better179',176,Q(358,109375),3600),
        ('swap179',179,Q(554,171875),5400),
        ('mean209',209,Q(48,15625),33600),
        ('horizon',1037,Q(48,15625),33600)
    ]:
        path=here/(name+'.json')
        if name=='better179':
            assert runpy.run_path(str(here/'improve.py'))['encoded']()==path.read_bytes()
        ver['check'](path)
        doc=base['law']['load'](path.read_bytes())
        first,middle,last=doc['layers']
        assert first==orig['layers'][0] and len(last)==n
        assert all((a['read'],a['skip'])==(b['read'],b['skip'])
                   for a,b in zip(middle,orig['layers'][1],strict=True))
        fees=table(doc)
        assert len(fees)==3150 and set(fees)==set(old)
        assert mean(fees)==m and max(fees.values())==Q(17,252)
        assert all(x<=old[key] for key,x in fees.items())
        assert sum(weight(h) for (h,a,b),x in fees.items() if x<old[h,a,b])==u
        if name in ('horizon','mean209'):
            assert all(v*336==center(h+(a,),b) for (h,a,b),v in fees.items())
        if name=='mean209':
            pieces=runpy.run_path(str(here/'problem.py'))['components']
            assert sum(bool(r['skip']) and not any(r['read']) for r in last)==27
            assert sum(bool(r['skip']) and pieces(r)[1]>0 and pieces(r)[1]+sum(map(Q,r['skip'].values()))==1
                       for r in last)==99
            assert sum(not r['skip'] and pieces(r)[1]==1 for r in last)==39
            assert sum(not r['skip'] and pieces(r)[1]==0 for r in last)==44
    print('PASS all four continuations, centers and weighted comparisons')
if __name__=='__main__':main()
