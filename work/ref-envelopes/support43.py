from pathlib import Path
import runpy, os, sys, platform
from fractions import Fraction as Q
assert __debug__ and os.nice(0)>=15
print(platform.platform(),platform.machine(),sys.version,'nice',os.nice(0))
wd=Path(__file__).resolve().parent
env=runpy.run_path(str(wd.parent/'common/rows.py'))
globals().update({k:v for k,v in env.items() if not k.startswith('__')})
alpha,beta,gamma,omega=Q(123,112),Q(69,56),Q(45,112),Q(15,112)
import json,gzip
d,x=json.loads(gzip.decompress((wd.parent/'ref-move/zero188.json.gz').read_bytes()))
_,rs,labs=d['layers']
for i,r in enumerate(rs):
 for c,z in enumerate([r['next_skip'],*r['next_read']],-1):
  if '43' in z:print(i,c,z['43'],(-2,a(1,4))in sp[i,c],support((i,c),local(1)))
