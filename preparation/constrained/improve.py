"""Change four conditional read rows in the published 179-state machine.

Run with no arguments, redirect stdout to a NEW file. Layer labels are zero-
based. This accepts the pinned input only. Checks every local exchange.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement
from collections import Counter
import json,sys

if not __debug__: raise SystemExit('Enable assertions')
home=Path(__file__).resolve().parent
reference=home.parent/'exact'/'data'/'machine179.json'
words=[''.join(t) for t in combinations_with_replacement('01234',5)]

def measure(row,c):
    assert not row['skip']
    law=Counter()
    for t,p in row['read'][c].items():
        y=words[int(t)]
        assert str(c) in y
        law[y.replace(str(c),'',1)]+=Q(p)
    assert sum(law.values())==1
    return law

def prepared(row):
    d=measure(row,0)
    for c in range(1,5):d &= measure(row,c)
    return sum(d.values())

def improve():
    data=reference.read_bytes()
    assert sha256(data).hexdigest()=='954bc17039052985f1840719c2d4ab504edf5452ff3ef08cd479f83c19e433e0'
    doc=json.loads(data)
    first,mid,last=doc['layers']
    for i,b in [(119,1),(129,2),(132,3),(141,4)]:
        row=mid[i]['next_read'][b]
        delta={31:3,33:3,173:4,77:-6,174:-4} if b<3 else {37:3,48:3,173:4,82:-6,175:-4}
        assert sum(delta.values())==0
        for c in range(5):
            out=Counter()
            for t,n in delta.items():
                out.update({y:n*x for y,x in measure(last[t],c).items()})
            assert not any(out.values())
        assert sum(prepared(last[t])*n for t,n in delta.items())==10
        for t,n in delta.items():
            dest=str(t)
            v=Q(row.get(dest,0))+Q(n,252)
            assert v>=0
            if v:row[dest]=str(v)
            else:del row[dest]
        used={}
        for h,entry in zip(words,first,strict=True):
            for a,r in enumerate(entry['next_read']):
                v=Q(entry['next_skip'].get(str(i),0))+Q(r.get(str(i),0))
                if v:used[h+str(a)]=v
        assert used=={''.join(sorted('01234'.replace(a,'')+str(b)))+a:Q(1,2)
                      for a in '1234' if a!=str(b)}
    return doc
def encoded():
    return (json.dumps(improve(),sort_keys=True,separators=(',',':'))+'\n').encode('ascii')
if __name__=='__main__':sys.stdout.buffer.write(encoded())
