"""Static transition witness checked by both implementations of the published decoder."""
import runpy,json
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
env=runpy.run_path(str(here/'family.py'))
s=env['s']
original,axes=env['family']('static191')
assert len(axes)==392 and {i for mode,i,c,j in axes}==set(range(171,191))
assert all(mode==1 for mode,i,c,j in axes)
points=[(s['bary'],s['bary'])]
points.extend((s['bary'],s['unit'](j)) for j in range(1,5))
points.extend((s['unit'](i),s['unit'](j)) for i,j in s['grid'])
points.append((s['vector']('1/2,1/3,1/9,1/18'),s['vector']('1/22,2/22,8/22,11/22')))
seen=set()
for k,(p,q) in enumerate(points):
    data=env['build'](p,q,static=True)
    table=json.loads(data)
    if k==0:assert data==(here/'static191/static191.json').read_bytes()
    assert table['layers'][:2]==original['layers'][:2]
    assert table['layers'][2][:171]==original['layers'][2][:171]
    assert data not in seen
    seen.add(data)
for bad in ({'width':190},{'width':194},{'mask':1}):
    try:env['build'](p,q,static=True,**bad)
    except ValueError:pass
    else:raise AssertionError(bad)
from itertools import combinations
from fractions import Fraction as Q
I=env['I']
for n in (1,2):
    for group in combinations(I,n):
        p=tuple(Q(int(i in group),n) for i in I)
        core=None
        last=[]
        for q in (*map(s['unit'],I),s['vector']('1/2,1/3,1/9,1/18')):
            layers=json.loads(env['build'](p,q,width=190,static=True))['layers']
            if core is None:core=layers[:2]
            assert layers[:2]==core
            last.append(layers[2])
        assert len(last[0])==190
        assert sum(any(row!=a[0] for row in a) for a in zip(*last,strict=True))==8
print('PASS 22 common transitions, 171 constant responses, three rejected options,')
print('PASS 50 short static completions, 10 transition tables, 8 moving responses per table')
