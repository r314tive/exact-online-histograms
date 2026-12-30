"""Independent exact check of additional static-table certificates."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,runpy
from collections import Counter
from itertools import product
if not __debug__:raise SystemExit('enable assertions')
here=Path(__file__).resolve().parent
sy=runpy.run_path(str(here.parent/'blindterminal'/'symbolic.py'))
pub=runpy.run_path(str(here/'published.py'))
get=sy['get']
check=sy['audit']
check.__globals__['counts']=Counter((sy['w'](*h[:5]),h[5])for h in product(range(5),repeat=6))
base=get(sy['SOURCE'])
ans,_,_,_=check(base,[],176,None)
def audit(name):
    loc=here.parent/name
    def load(f):
        p=loc.with_name(loc.name+f+'.json')
        print(p.name,hashlib.sha256(p.read_bytes()).hexdigest())
        return get(p)
    d,rows=load(''),load('-axes')
    assert all(r[0]==1 for r in rows)
    assert d['layers'][0]==base['layers'][0]
    n=len(d['layers'][2])
    z,out,br,s=check(d,rows,n,None)
    sy['compare'](ans,z)
    D={tuple(r[:4]):tuple(map(Q,r[4:]))for r in rows}
    P=pub['output_axes'](D,0);R=pub['output_axes'](D,1)
    print('PASS additional common table',name,'width',n,'response counts',len(P),len(R),len(P.keys()|R.keys()),
          'rank histograms',sorted(Counter(P.values()).items()),sorted(Counter(R.values()).items()))
if __name__=='__main__':
    for name in sys.argv[1:]or ['search186/uniform190']:audit(name)
