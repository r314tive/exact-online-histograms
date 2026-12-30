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
i,j=2,1
for z in [*((K[i]+k,j) for k in range(2,6)),(W[i],j),R(i,j)]:
 print(z,support(z))
 for c,t in sorted(sp[z]):
  if c in (-1,-2) and (len(t)==5 or t==U[i] or t in (a(j,3),a(j,4))):
   print(fmt((c,t)),rowstr((S if c==-1 else P)(z,t)))
