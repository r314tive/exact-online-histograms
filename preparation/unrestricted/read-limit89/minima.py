"""Common skip and preparation minimizers across each pair of 16-corner grids.
Read-only. Base inputs are only JSON, plus family.py for the d=5 rescaling.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
from math import lcm
import os,json,runpy
assert __debug__
wd=Path(__file__).resolve().parent
A=range(5)
Y=list(combinations_with_replacement(A,5)); yidx={y:k for k,y in enumerate(Y)}
X=[tuple(yidx[tuple(sorted((*v,c)))]for c in A) for v in combinations_with_replacement(A,4)]
def data(name):
    if name=='lower-cap':return runpy.run_path(str(wd/'family.py'))['build'](Q(5))
    p=wd if name=='cap' else wd.parent/'limit189'
    return tuple(json.loads((p/(name+x+'.json')).read_text())for x in ('','-axes'))
def values(name):
    doc,axes=data(name)
    grid={}
    for i,r in enumerate(doc['layers'][2]):
        for c,row in enumerate([r['skip'],*r['read']],-1):
            for y,x in row.items():
                grid[i,c,int(y)]=[Q(x)]*16
    for _,l,c,y,*a in axes:
        r=grid[l,c,y]
        for k,(i,j)in enumerate(product(range(4),range(4))):r[k]+=Q(a[i])+Q(a[4+j])
    assert min(min(v) for v in grid.values())>=0
    return grid
z=(Q(),)*16
for a,b in [('pair-4','pair-5'),('high-5','high-25_3'),('lower-cap','cap')]:
    grids=values(a),values(b)
    for l in range(189):
        for y in range(126):
            assert any(all((l,c,y)not in g for g in grids)for c in A),(a,b,l,y)
        for ids in X:
            allow=set(A)
            for g in grids:
                if any((l,c,ids[c])not in g for c in allow):
                    if any((l,c,ids[c])not in grids[0] and (l,c,ids[c])not in grids[1] for c in allow):break
                for r in zip(*(g.get((l,c,ids[c]),z)for c in A)):
                    m=min(r)
                    allow={c for c in allow if r[c]==m}
                    assert allow,(a,b,l,ids)
    print('PASS',a,b,'32 corners',189*126,'skip minima,',189*70,'preparation minima')
