"""Classify every active squarefree block, expanding diagonal orbits.
A column j denotes the old histogram missing letter j.
Zeros from omitted cells participate in the off-diagonal test.
"""
from collections import Counter
import sys
from pathlib import Path
import json
from itertools import permutations
from functools import lru_cache
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import audit_new as f
A=tuple(range(5))
@lru_cache(maxsize=256)
def maps(part):
    perm=[p for p in permutations(A) if all(part[i]==part[p[i]] for i in A)]
    return {(a,j):sorted({5*p[a]+p[j] for p in perm}) for a in A for j in A}
def inspect(case):
    name,ref=next((k,r) for k,r in json.loads((f.KIT/'convert/reference.json').read_text()).items() if k.split('-')[1]==case)
    c=bytes(map(int,case))
    report=Counter()
    states={}
    examples={}
    n=0
    prev=None
    for key,v in f.data(name,ref):
        n+=1
        if key[3]!=88 or key[-15:-13]==b'-1':continue
        raw=key[7:-13]
        if raw!=prev:
            prev=raw
            g=key[7:16:2].translate(f.f.DIGITS)
            hh=key[19:-13].replace(b'-1',b'5')[::2].translate(f.f.DIGITS)
            a=hh[-1];stamp=g+hh[:-1]
            table=maps(f.part(c,g,hh[:-1]))
            state=states.get(stamp)
        y=key[-10:-1:2].translate(f.f.DIGITS)
        if max(y)>2 or y.count(0)>1:continue
        z=f.Y[a,y]
        if max(z)!=1:continue
        j=z.index(0)
        if state is None:state=states[stamp]=[0]*25
        for idx in table[a,j]:
            assert not state[idx]
            state[idx]=v
        report['simple_entries']+=1
    assert n==ref['records']
    for stamp,d in states.items():
        report['active']+=1
        assert len({sum(d[i:i+5]) for i in range(0,25,5)})==1
        off=[{d[5*a+j] for a in A if a!=j} for j in A]
        if max(map(len,off))==1:
            diag={next(iter(off[j]))-d[5*j+j] for j in A}
            assert len(diag)==1
            q=next(iter(diag))
            label='tied' if q==0 else 'subtract' if q>0 else 'add'
        else:
            label='other'
            report['other_nonzeros']+=sum(int(bool(x)) for x in d)
            report['off'+str(max(map(len,off)))]+=1
        report[label]+=1
        examples.setdefault(label,{'stamp':list(stamp),'table':[d[i:i+5] for i in range(0,25,5)]})
    truth=json.loads((here/'counts'/(case+'.json')).read_text())['stats']
    assert truth.get('small_tied',0)==report['tied'] and truth['small_active']==report['active']
    assert truth['simple_entries']==report['simple_entries']
    print(case,dict(report),flush=True)
    return report,examples
if __name__=='__main__':
    if not __debug__:raise SystemExit("use Python with assertions enabled")
    total=Counter()
    results={}
    for c in ('50000','11111','41000','32000','21110','22100','31100'):
        stat,samples=inspect(c)
        results[c]=dict(counts=stat,samples=samples)
        total.update(stat)
    print('ALL',dict(total))
    results['summary']=total
    assert results==json.loads((here/'square-summary.json').read_text(encoding="ascii"))
    print("PASS squarefree census")
