"""One18 shares D2 on N2 and R21, despite privacy of every T-supplier."""
from pathlib import Path
import json,itertools,os
from fractions import Fraction as Q
assert __debug__
V=list(itertools.combinations_with_replacement(range(5),4))
Y=list(itertools.combinations_with_replacement(range(5),5))
doc=json.loads((Path(__file__).resolve().parents[1]/'slicelower/one18.json').read_bytes())
_,middle,last=doc['layers']
index='175'
for s,b in [(33,0),(34,1),(34,3),(34,4)]:
    w=middle[s]['next_read'][b]
    assert Q(w[index])>0
    print(s,b,w)
law=last[int(index)]
def val(c,v):
    y=Y.index(tuple(sorted((*v,c))))
    return Q(law['read'][c].get(str(y),0))
for c in range(5):
    residual={''.join(map(str,v)):p for v in V if (p:=val(c,v)-min(val(k,v) for k in range(5)))}
    print('input',c,'residual on 175',residual)
    assert sum(residual.values())>0
