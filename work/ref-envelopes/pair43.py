from pathlib import Path
import runpy, os, sys, platform
from fractions import Fraction as Q
assert __debug__ and os.nice(0)>=15
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd.parent/'common/rows.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('__')})
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
def rowstr(v):
 return ' '.join((str(a)+'*'+ (str(lp.var[k]) if k!=-1 else '1')) for k,a in basis.reduce(v).items())
for z in ((65,3),(134,3),(138,1)):
 print(z,support(z),z in pure)
 for v in [S(z,sub(1,2)),P(z,n(1,2)),P(z,a(1,4)),proj(z,n(1,2)),proj(z,a(1,4))]: print(rowstr(v)[:750])
