"""Finite local supports for the alternative rank-one exclusion."""
from pathlib import Path
import os,runpy,platform,sys
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
ctx=runpy.run_path(str(Path(__file__).parent.parent/'common'/'rows.py'))
globals().update({k:v for k,v in ctx.items() if not k.startswith('__')})
for i,j in permutations(I,2):
    rest=notin(i,j)
    allowed={(-1,sub(i,k))for k in rest|{0}}|{(-2,n(i,k))for k in rest}|{(-2,a(i,j))}
    for z in [L(j,i),L(i,j)]:
        assert sp[z]&local(i)==allowed
    for z in [E(i)]:
        for x,y in combinations(set(A)-{i},2):
            v=word(i,*(set(A)-{x,y}))
            assert proj(z,v)==locDelta(z,i,x,y),(z,i,x,y,v,proj(z,v),locDelta(z,i,x,y),support(z))
    z=(K[j]+2,i)
    assert foot(z)<=edges(i)
    for k in rest:
        eq((1,proj(z,a(i,k))),(-1,proj(z,n(i,j))),(-3,P(z,a(i,k))))
    print('PASS local',i,j)
print('PASS all type d checks')
