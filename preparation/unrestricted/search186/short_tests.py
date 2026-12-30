"""Exercise the combined CLI implementation on each p-fixed branch."""
from pathlib import Path
from fractions import Fraction as Q
import runpy,os,sys,platform
if not __debug__:raise SystemExit("enable assertions")
home=Path(__file__).resolve().parent
print(platform.platform(),sys.version,'nice',(os.nice(0) if hasattr(os,'nice') else 'n/a'))
obj=runpy.run_path(str(home/'bounds.py'))
for p0 in [[0,0,0,1],[0,1,0,1],[1,2,3,7]]:
  p=tuple(Q(t,sum(p0))for t in p0)
  for q0 in [[1,1,1,1],[2,9,21,5]]:
    q=tuple(Q(t,sum(q0))for t in q0)
    pts=[(p,obj['env']['bar']),(p,q)]
    assert len(obj['solve'](pts,obj['env']['certificate'](pts),[0,1]))==2
