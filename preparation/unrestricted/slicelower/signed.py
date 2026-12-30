"""Intersect the support restrictions forced by cancellation on 24 rows Z."""
from pathlib import Path
from itertools import permutations
import runpy
assert __debug__
globals().update({s:v for s,v in runpy.run_path(str(Path(__file__).parent/'lower.py')).items() if not s.startswith('__')})
for r1 in I:
    for t1 in notin(r1):
        need={(-2,V(r1,b)) for b in notin(r1,t1)}
        pool=set().union(*sp.values())
        for perm in permutations(notin(r1)):
            mapping=dict(zip('01234',map(str,(0,*perm,r1))))
            def change(w0):
                return ''.join(map(mapping.__getitem__,w0))
            y0=sum((mu(change(w0))for w0 in m1+m2[:1]),Counter())
            y0.subtract(mu(change(m2[1])))
            assert all(v>=0 for v in y0.values())
            assert all(y0[K[i]]==0 and y0[K[i]+1]==92 for i in I)
            candidates={(s,t)for s in +y0 for t in (0,-1)if need<=sp[s,t]}
            pool&=set().union(*(sp[z]for z in candidates))
        assert pool==sp[Pstar(r1)] and not any((-1,word(0,0,b,b,u)) in pool for b in I for u in notin(b))
print('PASS every compatible counter-mover fits P* on all 12 edge pairs, no S_00bbu')
