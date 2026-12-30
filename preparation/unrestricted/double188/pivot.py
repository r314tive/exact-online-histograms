"""Finite exact checks for the R-pivot argument, with no external solver."""
from pathlib import Path
import os,runpy,platform,sys
assert __debug__
print(platform.platform(),platform.machine(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
ctx=runpy.run_path(str(Path(__file__).parent.parent/'common'/'rows.py'))
globals().update({k:v for k,v in ctx.items() if not k.startswith('__')})
beta=Q(69,56)
alpha=Q(123,112)
for j,i in permutations(I,2):
    v=V(i,j)
    # Exact on exposed face, before fixing the individual seventh skips.
    eq((beta,S(R(j,i),skip(j))),(-beta,S(Qb(j),skip(j))),(-alpha,S(B(i),skip(j))))
    eq((1,P(R(j,i),v)),(-1,P(Qb(j),v)))
    eq((1,proj(R(j,i),v)),(-3,P(R(j,i),v)),(1,S(R(j,i),skip(j))))
    assert foot(R(j,i))&shared=={V(j,k) for k in notin(j)}
    assert all(not(foot(R(j,i))&edges(k)) for k in notin(i))
    assert {t for c,t in sp[R(j,i)]if c==-1 and t.count(0)>=2 and len(set(t))==4}=={skip(j)}
    print('PASS R',j,i,'local',sorted(k for k in I if foot(R(j,i))&edges(k)),'shared',sorted(map(short,foot(R(j,i))&shared)))
print('PASS 12 R rows')
