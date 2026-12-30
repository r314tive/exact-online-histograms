"""Finite applicability checks for deleting the one pure mover from
the step-185 and LOCAL rank arguments. The analytic implication is in the rank paper.
"""
from pathlib import Path
from fractions import Fraction as Q
import runpy, os, platform, sys
if not __debug__:
    raise SystemExit('use python3 -IBS transfer.py')
here=Path(__file__).resolve().parent
print(platform.platform(),platform.machine(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
src=runpy.run_path(str(here.parent/'static186'/'check.py'))
for name in 'I A K B H S P sp q w U D by pure star coord delta combine eq one rows V d touch allpure base2 sel h r'.split():
    globals()[name]=src[name]
ctx=src['proof']
FMN=ctx['FMN']
reads=ctx['reads']
g0=ctx['g0']
graphs={(s,t)for b,z,mu in g0 if z in sel for s,u in mu for t in (b,-1)if (s,t)in by}
centres={(K[j]+a,i)for i in I for j in I if i!=j for a in (0,2)}
uonly={ab for ab in pure if by[ab]<={(-2,u)for u in U.values()}}
hs=set(map(h,I))
test=allpure-hs
ordinary=base2|reads|{H,*map(B,I)}
assert len(test)==850 and len(ordinary)==59
assert graphs|centres|FMN|uonly<=test
assert ordinary.isdisjoint(hs)
assert all((K[i]+2,0)in test for i in I)
assert all(not sp(h(i))&{(-1,w(0,0,t,t,k)) for t in I for k in I if t!=k} for i in I)
print('PASS no h on 251 graphs, FMN, pure U directions, C rows, 59 ordinary or skip-pair witnesses')
print('Pure rows on 251 graphs',len(graphs),'FMN',len(FMN),'C terms',len(centres),'U-only',len(uonly))
for i in I:
    for v in D:
        eq(*[(1,P((K[j],i),v))for j in I],(-Q(336,41)*int(i in v),one))
print('PASS constant sums on all four K sources at each nonzero seventh letter')
for i in I:
    for j in I:
        if i==j:continue
        z=(K[i]+2,j)
        assert not touch(z) and z in test
print('PASS 12 contact-free local suppliers')
