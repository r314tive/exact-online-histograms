"""Integration audit of the coordinator's Witness.make, using the separate symbolic verifier."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,runpy,os,sys,platform
from itertools import combinations
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
src=here.parent/'terminal-exact'
print(platform.platform(),sys.version,(os.nice(0) if hasattr(os,'nice') else 'n/a'))
for p in [here/'generator.py',here/'symbolic.py',src/'witness.py',src/'integers.py']:
    print(hashlib.sha256(p.read_bytes()).hexdigest(),p.name)
g=runpy.run_path(str(src/'witness.py'))
v=runpy.run_path(str(here/'symbolic.py'))
engine=g['Witness']()
orig=v['get'](v['SOURCE'])
audit=v['audit']
audit.__globals__['counts']=v['Counter']((v['w'](*h[:5]),h[5]) for h in v['product'](v['A'],repeat=6))
special=[*v['E4'],*(tuple(Q(i in j,2)for i in v['I'])for j in combinations(v['I'],2))]
almost=Q(1,10**18)
extra=[(Q(1,2)-almost,Q(1,2)+almost,0,0),(0,almost,1-almost,0),(Q(4,17),0,Q(3,17),Q(10,17))]
q=tuple(Q(x,37)for x in (1,5,12,19))
for p in special+extra:
    doc,N=engine.make(p,q)
    assert N==(185 if p in special else 186)
    assert doc['layers'][0]==orig['layers'][0]
    print('checking',tuple(map(str,p)),'asymmetric q',tuple(map(str,q)),N)
    audit(doc,[],N,p,only_q=q)
print('PASS all ten exceptional p, two near-boundary p, one rank-three support, asymmetric q')
